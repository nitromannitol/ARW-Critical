import DivisibleEndpointAudit.Vocabulary.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Variance

/-
The law of the masses and its moments, word for word from `RWRS/Scenery.lean` of the library
nitromannitol/Divisible-Sandpile-RWRS at commit
e462cafefedccc724eddb3015fde8800b54dc347.
-/

open MeasureTheory
open scoped ENNReal

namespace RWRS

/-- The law of an i.i.d. field indexed by `V` with common marginal `ν`. -/
noncomputable def iidLaw (V : Type*) (ν : Measure ℝ) : Measure (V → ℝ) :=
  Measure.infinitePi fun _ : V => ν

/-- `E[σ⁺]`, in `[0,∞]`. -/
noncomputable def posPart (ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal z ∂ν

/-- `E[σ⁻]`, in `[0,∞]`. -/
noncomputable def negPart (ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (-z) ∂ν

/-- The extended expectation `E[σ] ∈ [-∞,∞]` of `ssec:notation`. -/
noncomputable def extMean (ν : Measure ℝ) : EReal := (posPart ν : EReal) - (negPart ν : EReal)

/-- `E[(σ⁺)^p]`, in `[0,∞]`. -/
noncomputable def posMoment (ν : Measure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (max z 0 ^ p) ∂ν

end RWRS
