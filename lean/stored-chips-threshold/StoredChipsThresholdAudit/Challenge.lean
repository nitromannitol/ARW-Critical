import StoredChipsThresholdAudit.Vocabulary.AlmostSure

/-!
# Particles with bounded storage: the Poisson threshold (statement over Mathlib only)

A site of `ℤ^d` holds a height in `{0, ..., B}`. A particle that arrives at a site of height `h`
moves the height to `k`, drawn from the row `K h` of a fixed irreducible stochastic matrix with
`K h k = 0` for `k > h + 1`, and the other `h + 1 - k` particles jump, each to a uniform nearest
neighbour, independently. `rhoc R d` is the supremum of the Poisson means at which the numbers of
jumps from the origin in the centred cubes stay bounded almost surely.

* `ThresholdIsDensity`: the driven chain has exactly one stationary law on every nonempty finite
  set, `rhoc R d` lies in `(0, B]`, and the average height on cubes concentrates at it.
* `FixationThreshold`: for independent inputs of mean `p` with a finite exponential moment there is
  almost sure fixation for `p < rhoc R d`; for `p > rhoc R d`, if every value has positive
  probability, fixation does not hold almost surely.
* `FixationThresholdFull`: in the last case fixation fails almost surely.

To read this file one needs the two files of `Vocabulary/`, which import only Mathlib. The proofs
are the two intentional `sorry` of the challenge. Permitted axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

set_option autoImplicit false

open StoredChips HeightStacks.Threshold

namespace StoredChipsThresholdAudit

/-- **The threshold theorem.** For every rule with bounded storage and every `d ≥ 1` the Poisson
threshold is the density of the stationary laws, and it separates almost sure fixation from its
failure for independent inputs with a general law. -/
theorem threshold_and_fixation :
    ThresholdIsDensity ∧ FixationThreshold := by
  sorry

/-- **Fixation fails above the threshold.** For independent inputs with a general law, fixation
holds almost surely below the threshold and, if every value has positive probability, fails almost
surely above it. -/
theorem fixation_threshold_full :
    FixationThresholdFull := by
  sorry

end StoredChipsThresholdAudit
