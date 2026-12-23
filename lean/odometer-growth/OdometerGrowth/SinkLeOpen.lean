/-
The open odometer dominates the sink odometer. The open odometer, set to `0`
off `A`, stabilizes `η` in `A` and vanishes on the boundary, so the least such function lies below
it.
-/
import OdometerGrowth.Counts

noncomputable section

namespace OdometerGrowth

theorem sinkLeOpen : SinkLeOpen := by
  intro d hd η A hA x
  have hne : (RandomSandpile.stabilizing (A.indicator η) Set.univ).Nonempty :=
    RandomSandpile.PegdenSmartRegularity.stabilizing_nonempty_of_finset hd _ hA.toFinset
      fun z hz => by rw [Set.indicator_of_notMem (by simpa using hz)]
  obtain ⟨h0, hst⟩ :=
    RandomSandpile.mem_stabilizing_univ.1 (RandomSandpile.isLeast_freeOdometer hne).1
  rw [wSink_eq, vOpen_eq]
  set v := RandomSandpile.freeOdometer η A with hv
  have hle : ∀ y, A.indicator v y ≤ v y := fun y => by
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact h0 y
  have hu : A.indicator v ∈ RandomSandpile.stabilizingOpen η A := by
    refine ⟨⟨⟨fun y => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩, fun y hy => ?_⟩
    · exact Set.indicator_nonneg (fun z _ => h0 z) y
    · exact Set.indicator_of_notMem (fun h => hy (RandomSandpile.subset_dClosure A h)) _
    · have hlap : LatticeProb.Sandpile.lap (A.indicator v) y ≤ LatticeProb.Sandpile.lap v y :=
        LatticeProb.Sandpile.lap_le_lap_of_le hle (Set.indicator_of_mem hy _)
      have h := hst y
      rw [Set.indicator_of_mem hy] at h
      linarith
    · exact Set.indicator_of_notMem (RandomSandpile.mem_bdry.1 hy).1 _
  exact (RandomSandpile.openOdometer_le hu x).trans (hle x)

end OdometerGrowth

#print axioms OdometerGrowth.sinkLeOpen
