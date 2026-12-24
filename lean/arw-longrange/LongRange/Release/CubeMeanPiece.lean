import LongRange.StageBReleaseCalc
import LongRange.Release.CubeCoefPiece

/-!
# Means of functions of the coordinates

The coefficient of one coordinate is the mean of the difference, a centred coordinate which nothing
else reads has mean zero, and a bounded function has a bounded mean.
-/

namespace ArwLongrange
namespace StageB
namespace Release

private lemma cfSingle_holds : CfSingle := by
  intro V _ _ ρ f v
  unfold cf cmean
  rw [cube_split
    (fun i b => if i ∈ ({v} : Finset V) then (if b then 1 else -1) else (if b then ρ i else 1 - ρ i))
    (fun i b => bw (ρ i) b) f v (fun i hi => by funext b; simp [hi, bw]) (by simp [bw])]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [sub_eq_add_neg]

private lemma meanCentred_holds : MeanCentred := by
  intro V _ _ ρ h y hh
  unfold cmean
  rw [cube_split (fun i b => bw (ρ i) b) (fun i b => bw (ρ i) b) _ y (fun _ _ => rfl)
    (by simp [bw])]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp [hh, bw]
  ring_nf
  simp

private lemma meanBound_holds : MeanBound := by
  intro V _ _ ρ g M hρ hM
  have h := cube_sum_bound (fun i b => bw (ρ i) b) g M hM
  have h1 : ∀ i : V, |bw (ρ i) true| + |bw (ρ i) false| = 1 := by
    intro i
    simp [bw, abs_of_nonneg (hρ i).1, abs_of_nonneg (sub_nonneg.2 (hρ i).2)]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const_one, mul_one] at h
  exact h

theorem CubeMeanPiece_holds : CubeMeanPiece :=
  ⟨cfSingle_holds, meanCentred_holds, meanBound_holds⟩

end Release
end StageB
end ArwLongrange
