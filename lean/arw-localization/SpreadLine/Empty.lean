/-
Empty paths, in every dimension `d ≥ 1`, for the walk. The proofs are the public ones for
`d ≥ 2`; none of their steps needs more than `1 ≤ d` once the bound on the
number of visits of the walk is given with `gBound d m`.
-/
import SpreadLine.Forms
import ArwPoint.JumpsLeWalk
import ArwPoint.ArrowPush
import ArwPoint.BoxFinite
import ArwPoint.CapStab
import ArwPoint.CapBalance
import ArwPoint.CapPair
import ArwPoint.CapBarrier
import ArwPoint.DKProb
import ArwPoint.DKDet
import ArwPoint.SubStab
import ArwPoint.TupleBalance
import ArwPoint.KilledTuple
import ArwPoint.ShiftInv
import ArwPoint.StabCongr
import ArwPoint.VitaliChain
import ArwPoint.Peierls
import ArwPoint.Cover
import ArwPoint.EmptyAsm

open ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim

namespace SpreadLine

/-- **EmptyWalk** (its body is the type). Long empty paths are exponentially unlikely for the
walk. -/
theorem EmptyWalk_holds :
    WalkConcAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam) →
      EmptyPath (arwModel d lam) := fun hwc =>
  have boxFin := BoxFinite_holds hwc JumpsLeWalk_holds ArrowPush_holds
  EmptyAsm_holds
    (Cover_holds
      (DKProb_holds CapStab_holds (CapBalance_holds CapStab_holds) (CapPair_holds CapStab_holds)
        CapBarrier_holds)
      (DKDet_holds SubStab_holds CapStab_holds) boxFin SubStab_holds ShiftInv_holds
      (KilledTuple_holds TupleBalance_holds SubStab_holds) StabCongr_holds)
    VitaliChain_holds Peierls_holds

/-- `EmptyPathAll`, from the bound on the visits of the walk and local growth. -/
theorem emptyPathAll (hwc : WalkConcAll) (hgrow : GrowAll) : EmptyPathAll := fun d _ hd lam hlam =>
  EmptyWalk_holds hwc d hd lam hlam (hgrow d hd lam hlam)

end SpreadLine
