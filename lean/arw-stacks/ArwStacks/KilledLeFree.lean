/-
In dimension at least three the killed Green function of a finite set is at most the Green
function of the whole lattice.
-/
import ArwStacks.GreenPointwiseCut
import LatticeProb.Walk.GreenTwoSided.UpperBound
import LatticeProb.Walk.SimpleRandomWalkKernels.SRWDiag

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- In dimension at least three, `2d` times the killed Green function of any finite set is at
most the Green function of the whole lattice at the difference of the two points. -/
theorem KilledLeFree_of : KilledLeFree := by
  intro d hd V x y
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset V
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : 0 < d := by omega
    positivity
  have hfree : ∀ k, LatticeProb.srwHeat d k (x - y) = LatticeProb.srwHeat d k (y - x) := by
    intro k
    rw [← neg_sub y x, LatticeProb.srwHeat_neg]
  rw [LatticeProb.GreenTwoSided.killedGreenReal_eq_tsum_killedHeat_div (by omega) V x y,
    mul_div_cancel₀ _ hd0]
  unfold LatticeProb.srwGreenInf
  refine Summable.tsum_le_tsum (fun k => ?_)
    (LatticeProb.Network.summable_killedHeat (LatticeProb.Graph.Zd.latticeConnected d) V hq x y)
    (LatticeProb.summable_srwHeat hd (y - x))
  rw [← hfree]
  exact LatticeProb.GreenTwoSided.killedHeat_le_srwHeat_sub (V : Set (Site d)) k x y

end ArwStacks
