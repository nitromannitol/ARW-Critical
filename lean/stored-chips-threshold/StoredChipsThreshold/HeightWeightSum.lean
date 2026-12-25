import StoredChipsThreshold.StageReadings
import StoredChips.InvariantProbability
import StoredChips.SiteLaw

/-!
The sum over the heights after the two stages: if the weight of the heights `y` is at
most `C` times the product of an invariant probability at the sites, then the sum of the laws of the
runs from `y` is at most `C π_Q`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule State Heights)

namespace HeightStacks.Threshold.LargeJumps

variable {R : Rule}

/-- There is an invariant probability with which the law of the chains is that of the sampler. -/
lemma exists_mu (R : Rule) : ∃ mu : PMF (Fin (R.B + 1)), IsSiteLaw R mu (siteLaw R) := by
  obtain ⟨mu, hmu⟩ := (P1_holds R).1
  obtain ⟨κ, hκ⟩ := exists_isSiteLaw (R := R) hmu
  have h : ∃ κ, ∃ mu, IsSiteLaw R mu κ := ⟨κ, mu, hκ⟩
  unfold siteLaw
  rw [dite_eq_left h]
  exact h.choose_spec

lemma sum_rest_le (h8 : StationaryWeightBound) {mu : PMF (Fin (R.B + 1))}
    (hmu : IsSiteLaw R mu (siteLaw R))
    (d : ℕ) [NeZero d] (V : Finset (Site d)) (C : ℝ≥0∞) (w : Heights R V → ℝ≥0∞)
    (hw : ∀ y : Heights R V, w y ≤ C * ∏ i, mu (y i)) (E : Set (Heights R V)) :
    ∑ y : Heights R V, w y
        * stackLaw R d (extend y 0) {ω | (fun i : V => restartHeights V ω i) ∈ E}
      ≤ C * ENNReal.ofReal (StoredChips.prob (statVec R V) E) :=
  h8 R mu hmu d V C w hw E

end HeightStacks.Threshold.LargeJumps
