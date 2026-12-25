import StoredChipsThreshold.Main

/-!
The statements of `Challenge.lean`, proved by the library.
-/

set_option autoImplicit false

open StoredChips HeightStacks.Threshold

namespace StoredChipsThresholdAudit

/-- **The threshold theorem.** For every rule with bounded storage and every `d ≥ 1` the Poisson
threshold is the density of the stationary laws, and it separates almost sure fixation from its
failure for independent inputs with a general law. -/
theorem threshold_and_fixation :
    ThresholdIsDensity ∧ FixationThreshold := by
  exact StoredChips.threshold_and_fixation

/-- **Fixation fails above the threshold.** For independent inputs with a general law, fixation
holds almost surely below the threshold and, if every value has positive probability, fails almost
surely above it. -/
theorem fixation_threshold_full :
    FixationThresholdFull := by
  exact StoredChips.fixation_threshold_full

end StoredChipsThresholdAudit
