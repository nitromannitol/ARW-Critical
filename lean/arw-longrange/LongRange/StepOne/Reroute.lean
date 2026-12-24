/-
The inequality (a) for one pending jump at `j` of depth one (lines 183-211).
-/
import LongRange.StepOne.ValEnds

namespace ArwLongrange.StepOne

universe u

theorem Reroute_holds : Reroute.{u} := by
  have h : ValEnds.{u} := ValEnds_holds
  intro V _ _ P s p δ D j g hyp hδ a ha
  have hfuel : fuel D [(j, 1)] = 2 ^ D - 1 := by simp [fuel]
  exact (h V P s p δ D j g hyp hδ (2 ^ D - 1) le_rfl a [(j, 1)] hfuel.le (by simp)).1 ha

end ArwLongrange.StepOne
