/-
The sign of an instruction has mean `0`: the two directions have the same probability and a sleep
instruction has sign `0`.
-/
import ArwInterface.Fresh
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwInterface

theorem SignMean_holds : SignMean := by
  intro lam hlam
  have := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  have h : (instrLaw 1 lam).real {some (0, true)} = (instrLaw 1 lam).real {some (0, false)} := by
    refine congrArg ENNReal.toReal ?_
    simp [instrLaw, Measure.dirac_apply' _ (MeasurableSet.of_discrete (α := Instr 1)),
      Fintype.sum_prod_type]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_option, Fintype.sum_prod_type]
  simp [signOf, h]

end ArwInterface
