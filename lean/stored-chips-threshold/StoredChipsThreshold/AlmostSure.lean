import StoredChipsThreshold.ThresholdFromInputClaims

/-! Proposition 5.2 of the paper in full: above the density fixation fails almost
surely. The step from `FixationThreshold` is the end of the proof of Proposition 5.1:
an unbounded number of jumps at one site forces it at every neighbour, and finiteness everywhere is
a translation invariant event, so it has probability `0` or `1`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ArwMonotonicity
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

/-- If fixation does not hold almost surely, it fails almost surely. The law of the input is
any probability; neither its mean nor its support matters. -/
def FixatesOrFails : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) [IsProbabilityMeasure ν],
    ¬ FixatesFor R d ν →
    ∀ᵐ ω ∂(iidInput d ν).prod (StoredChips.stacksLaw R d),
      ¬ ∃ M : ℕ, ∀ n : ℕ, StoredChips.jumps (centred 0 n) ω.1 ω.2 0 ≤ M

/-- **Proposition 5.2**: with independent inputs of the law `ν` and mean `p` fixation
holds almost surely for `p < ρ_c`, and it fails almost surely for `p > ρ_c` if `ν` has full
support. -/
def FixationThresholdFull : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p →
    ((p : ℝ) < StoredChips.rhoc R d → FixatesFor R d ν) ∧
    ((∀ n, ν {n} ≠ 0) → StoredChips.rhoc R d < p →
      ∀ᵐ ω ∂(iidInput d ν).prod (StoredChips.stacksLaw R d),
        ¬ ∃ M : ℕ, ∀ n : ℕ, StoredChips.jumps (centred 0 n) ω.1 ω.2 0 ≤ M)

theorem fixationThresholdFull_of (h : FixationThreshold) (h0 : FixatesOrFails) :
    FixationThresholdFull := fun R d _ ν p hν =>
  haveI := hν.prob
  ⟨(h R d ν p hν).1, fun hs hp => h0 R d ν ((h R d ν p hν).2 hs hp)⟩

end HeightStacks.Threshold
