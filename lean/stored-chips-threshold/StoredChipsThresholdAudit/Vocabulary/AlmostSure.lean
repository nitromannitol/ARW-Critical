import StoredChipsThresholdAudit.Vocabulary.Statements

/-!
Fixation fails almost surely above the threshold: the definitions of the library file
`StoredChipsThreshold/AlmostSure.lean`, in the same order and under the same names. The claim is
`FixationThresholdFull`. `FixatesOrFails` is only a definition here: Lean names a small proof inside
`FixationThresholdFull` after it, and the comparator compares these names as well.
-/

set_option autoImplicit false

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

/-- **Fixation fails above the threshold.** With independent inputs of the law `ν` and mean `p`
there is almost sure fixation for `p < ρ_c`; for `p > ρ_c`, if every value has positive probability,
fixation fails almost surely. -/
def FixationThresholdFull : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p →
    ((p : ℝ) < StoredChips.rhoc R d → FixatesFor R d ν) ∧
    ((∀ n, ν {n} ≠ 0) → StoredChips.rhoc R d < p →
      ∀ᵐ ω ∂(iidInput d ν).prod (StoredChips.stacksLaw R d),
        ¬ ∃ M : ℕ, ∀ n : ℕ, StoredChips.jumps (centred 0 n) ω.1 ω.2 0 ≤ M)

end HeightStacks.Threshold
