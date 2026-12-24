/-
Below the critical density, the odometer of the stochastic sandpile at the origin has finite
moments of every order. This follows from its stretched exponential tail, since a power of a
number times a stretched exponential is summable. The proof is adapted from the one for activated
random walk in `lean/arw-spread/Spread/P11.lean`.
-/
import SandpileSpread.Shared
import Spread.P11

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

open ArwSpread.MomentsProof in
/-- Below `ρ_c`, the odometer of the sandpile at the origin has finite moments of every order,
given its stretched exponential tail. -/
theorem MomentsPiece_holds : MomentsPiece := by
  intro d _ hTail p hp n
  have := sLaw_prob d p
  obtain ⟨C, c, hc, hC⟩ := hTail p hp
  set P := sLaw d p
  -- Measurable sets containing the events `k + 1 ≤ u(0)` with the same measure.
  set S : ℕ → Set (SStacks d) :=
    fun k => toMeasurable P {ω | ((k + 1 : ℕ) : ℕ∞) ≤ sOdometer d ω 0} with hS
  have hmeas : ∀ k, MeasurableSet (S k) := fun k => measurableSet_toMeasurable _ _
  set f : ℕ → ℝ := fun k =>
    max C 0 * (((k : ℝ) + 1) ^ n * Real.exp (-c * Real.sqrt ((k : ℝ) + 1))) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have hfs : Summable f := (summable_pow_mul_exp n hc).mul_left _
  have hpt : ∀ ω, (ENat.toENNReal (sOdometer d ω 0)) ^ n
      ≤ 1 + ∑' k, (S k).indicator (fun _ => ((k : ℝ≥0∞) + 1) ^ n) ω := by
    intro ω
    refine (pow_le_tsum _ n).trans (add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_))
    by_cases h : ((k + 1 : ℕ) : ℕ∞) ≤ sOdometer d ω 0
    · have h' : sOdometer d ω 0 ∈ {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y} := h
      have h2 : ω ∈ S k :=
        subset_toMeasurable P {ω : SStacks d | ((k + 1 : ℕ) : ℕ∞) ≤ sOdometer d ω 0} h
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h2]
    · have h' : sOdometer d ω 0 ∉ {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y} := h
      rw [Set.indicator_of_notMem h']
      positivity
  calc ∫⁻ ω, (ENat.toENNReal (sOdometer d ω 0)) ^ n ∂P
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

end SandpileSpread
