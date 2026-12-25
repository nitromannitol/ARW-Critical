import StoredChipsThreshold.Claims

/-!
`StationaryWeightBound`, the form of `StationaryFromStored` that is used here: weights of at most
`C` times the product of `mu` for the kept heights give every event of the terminal heights at most
`C` times its probability under `π_V`.
-/

open MeasureTheory
open scoped ENNReal Classical
open StoredChips (Rule Heights)

namespace HeightStacks.Threshold

theorem stationaryWeightBound_holds : StationaryFromStored → StationaryWeightBound := by
  intro h8 R mu hmu d _ V C w hw E
  have hprob : ENNReal.ofReal (StoredChips.prob (statVec R V) E)
      = ∑ y ∈ Finset.univ.filter (· ∈ E), ENNReal.ofReal (statVec R V y) := by
    have h := ENNReal.ofReal_sum_of_nonneg (s := Finset.univ.filter (· ∈ E)) (f := statVec R V)
      fun y _ => ENNReal.toReal_nonneg
    rw [← h, Finset.sum_filter]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    by_cases hy : y ∈ E <;> simp [hy]
  calc _ ≤ ∑ x : Heights R V, C * ((∏ i, mu (x i)) * ∑ y ∈ Finset.univ.filter (· ∈ E),
          stackLaw R d (extend x 0) {ω | ∀ i : V, restartHeights V ω i = y i}) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul' (hw x) (le_trans (measure_mono fun ω hω => ?_)
          (measure_biUnion_finset_le _ _))
        exact Set.mem_iUnion₂.2 ⟨fun i => restartHeights V ω i,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hω⟩, fun _ => rfl⟩
    _ = _ := by
        rw [← Finset.mul_sum, hprob]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← h8 R mu hmu d V y, Finset.mul_sum]

end HeightStacks.Threshold
