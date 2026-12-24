/-
Empty paths, in every dimension `d ≥ 1`, for the woven lists. The proof is the public one for
`d ≥ 2`.
-/
import SpreadLine.Forms
import HighDim.Ident.WeavePiece
import ArwPoint.JumpsLeWalk
import ArwPoint.ArrowPush
import ArwPoint.CapStab
import ArwPoint.CapBarrier
import ArwPoint.DKDet
import ArwPoint.SubStab
import ArwPoint.TupleBalance
import ArwPoint.KilledTuple
import ArwPoint.ShiftInv
import ArwPoint.StabCongr
import ArwPoint.VitaliChain
import SandpilePoint.WovenMapPiece
import SandpilePoint.WovenLawPiece
import SandpilePoint.EntryIndepPiece
import SandpilePoint.BoxFinitePiece
import SandpilePoint.CapBalancePiece
import SandpilePoint.CapPairPiece
import SandpilePoint.DKProbPiece
import SandpilePoint.PeierlsPiece
import SandpilePoint.CoverPiece
import SandpilePoint.EmptyPathPiece

open ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint

namespace SpreadLine

/-- **EmptyWoven** (its body is the type). Long empty paths are exponentially unlikely for the woven
lists. -/
theorem EmptyWoven_holds :
    WalkConcAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d → Grow (wovenModel d) →
      EmptyPath (wovenModel d) := fun hwc =>
  have law := WovenLawPiece_holds WeavePiece_holds ArrowPush_holds
    (WovenMapPiece_holds WeavePiece_holds)
  have boxFin := BoxFinitePiece_holds hwc JumpsLeWalk_holds law.2.1 law.1
  have balance := CapBalancePiece_holds CapStab_holds EntryIndepPiece_holds law.1
  have pair := CapPairPiece_holds CapStab_holds EntryIndepPiece_holds law.1
  EmptyPathPiece_holds
    (CoverPiece_holds law.1
      (DKProbPiece_holds CapStab_holds law.1 balance pair CapBarrier_holds)
      (DKDet_holds SubStab_holds CapStab_holds) boxFin SubStab_holds law.2.2 ShiftInv_holds
      (KilledTuple_holds TupleBalance_holds SubStab_holds) StabCongr_holds)
    VitaliChain_holds (PeierlsPiece_holds law.1)

end SpreadLine
