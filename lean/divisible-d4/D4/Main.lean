/-
The main theorem of the divisible sandpile in dimension four, from the proved statements.
-/
import D4.Root
import D4.Proofs.All

namespace D4

/-- The scaling limit of the odometer in dimension four; no hypothesis is left. -/
theorem main_theorem : MainTheorem :=
  main_of_pieces S01_admissible_proved S10_input_proved S11_scaleLimit_proved
    S13_pinnedGrowth_proved M03_limit_proved M04_properties_proved H01_finitePoints_proved
    H02_finiteContinuous_proved H04_unique_proved H07_measurable_proved C21_coefficients_proved
    C26_chargeLimit_proved E12_evolutionLimit_proved R04_finite_proved R05_pinned_proved
    R10_limits_proved R17_lawBounds_proved R14_finiteDim_proved R15_gluing_proved

end D4
