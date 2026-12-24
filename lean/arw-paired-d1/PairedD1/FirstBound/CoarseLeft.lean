/-
`scale:le:coarse` under `P^L` with a source with values `0`, `1`, lines 455-457: `P^L` is at
most `n + 1` times the tree law.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem P1_CoarseLeft_holds (𝓜 : Set Model) : P1_CoarseLeft 𝓜 := by
  intro hT hCT
  have left : CoarseLeft 𝓜 := by
    obtain ⟨C, hC, H⟩ := hCT
    refine ⟨C, hC, fun lam hlam n hn h hh a c t ht => ?_⟩
    refine ((hT lam hlam n).2 _).trans
      ((mul_le_mul_right (H lam hlam n hn h hh a c t ht) _).trans (le_of_eq ?_))
    have e : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨left, fun lam hlam => ?_⟩
  obtain ⟨C, hC, H⟩ := left
  refine ⟨C + 1, by positivity, fun n hn h hh a c t ht => ?_⟩
  refine (measure_mono fun ω (hω : (_ : ℝ) < _) => ?_).trans
    ((H lam hlam n hn h hh a c t ht).trans (ENNReal.ofReal_le_ofReal ?_))
  · change (n : ℝ) + C * (Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1)) + t)
      < bigger (residS h ω 0 n a c)
    refine lt_of_le_of_lt ?_ hω
    have ht0 : 0 ≤ t := by linarith
    set X := t * (|(a : ℝ)| + |(c : ℝ)|) with hX
    have hX0 : 0 ≤ X := by positivity
    have hs : Real.sqrt (X / (n + 1)) ≤ Real.sqrt X :=
      Real.sqrt_le_sqrt (div_le_self hX0 (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    have h1 := mul_le_mul_of_nonneg_left hs hC.le
    have h2 := mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) n)
    have h3 := Real.sqrt_nonneg X
    have h4 := Nat.cast_nonneg (α := ℝ) n
    nlinarith
  · have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := le_self_pow₀ h1 two_ne_zero
    exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)

end ArwHyper
