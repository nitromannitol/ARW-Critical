/-
The law of one step: its values, and that it is a probability measure.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace StepLawFacts

variable {d : ℕ}

lemma eq_tsum (α : ℝ) (s : Set (Site d)) :
    stepLaw d α s = ∑' x, s.indicator (fun x => ENNReal.ofReal (stepP α x)) x := by
  rw [stepLaw, Measure.sum_apply _ .of_discrete]
  congr 1
  funext x
  rw [Measure.smul_apply, Measure.dirac_apply' _ .of_discrete]
  by_cases h : x ∈ s <;> simp [h]

lemma single (α : ℝ) (y : Site d) : stepLaw d α {y} = ENNReal.ofReal (stepP α y) := by
  rw [eq_tsum, tsum_eq_single y]
  · simp
  · intro x hx
    simp [hx]

lemma zero (α : ℝ) : stepLaw d α {(0 : Site d)} = 0 := by
  rw [single]
  simp [stepP, weight]

lemma prob (α : ℝ) (h0 : ∀ y : Site d, 0 ≤ stepP α y)
    (h1 : HasSum (fun x : Site d => stepP α x) 1) : IsProbabilityMeasure (stepLaw d α) := by
  refine ⟨?_⟩
  rw [eq_tsum, Set.indicator_univ, ← ENNReal.ofReal_tsum_of_nonneg h0 h1.summable, h1.tsum_eq,
    ENNReal.ofReal_one]

end StepLawFacts
end Short
end ArwLongrange
