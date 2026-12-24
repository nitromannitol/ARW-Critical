/-
In dimension at least three the Green function of the whole lattice is at least a constant times
the distance to the power `2 - d`.  It is at least `2d` times the killed Green function of a box
twice as large as the distance, for which the library has the lower bound.
-/
import ArwStacks.GreenFreeCut
import LatticeProb.Walk.GreenTwoSided.LowerBound
import LatticeProb.Walk.GreenTwoSided.UpperBound
import LatticeProb.Walk.SimpleRandomWalkKernels.SRWDiag

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- In dimension at least three the Green function of the whole lattice at `z` is at least
`c (1 + |z|) ^ (2 - d)`. -/
theorem FreeLower_of : FreeLower := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc, h⟩ := LatticeProb.GreenTwoSided.killedGreenReal_ge_box (d := d) (by omega) 1
  refine ⟨c, hc, fun z => ?_⟩
  set m : ℕ := supNorm z + 1 with hm
  have hB : ∀ w ∈ LatticeProb.box d (m + m), w ∈ box d (m + m) := fun w hw =>
    Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 (hw k))
  have h0 : (0 : Site d) ∈ LatticeProb.box d m := by
    intro k
    rw [Pi.zero_apply, abs_zero]
    exact Int.natCast_nonneg _
  have hz : z ∈ LatticeProb.box d m := by
    intro k
    have h1 : (z k).natAbs ≤ supNorm z :=
      Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ k)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (by omega : (z k).natAbs ≤ m)
  have hlow := h m m (by omega) (by omega) (box d (m + m)) hB 0 h0 z hz
  -- the killed function is at most the free one
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (box d (m + m))
  set g := LatticeProb.Graph.killedGreenReal (LatticeProb.lattice d)
    (box d (m + m) : Set (Site d)) 0 z with hg
  have hup : 2 * (d : ℝ) * g ≤ LatticeProb.srwGreenInf d z := by
    have hd0 : (2 * (d : ℝ)) ≠ 0 := by
      have : 0 < d := by omega
      positivity
    rw [hg, LatticeProb.GreenTwoSided.killedGreenReal_eq_tsum_killedHeat_div (by omega),
      mul_div_cancel₀ _ hd0]
    unfold LatticeProb.srwGreenInf
    refine Summable.tsum_le_tsum (fun k => ?_)
      (LatticeProb.Network.summable_killedHeat (LatticeProb.Graph.Zd.latticeConnected d)
        (box d (m + m)) hq 0 z)
      (LatticeProb.summable_srwHeat hd z)
    refine (LatticeProb.GreenTwoSided.killedHeat_le_srwHeat_sub _ k 0 z).trans_eq ?_
    rw [zero_sub, LatticeProb.srwHeat_neg]
  have hg0 : 0 ≤ g := le_trans (by positivity) hlow
  have h1 : g ≤ 2 * (d : ℝ) * g := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hcast : (1 : ℝ) + (supNorm z : ℝ) = (m : ℝ) := by
    rw [hm]; push_cast; ring
  rw [hcast]
  exact hlow.trans (h1.trans hup)

end ArwStacks
