/-
Visit counts of the walks, their parities and `p:high` for activated random walk, in every dimension
`d ≥ 1`.
-/
import SpreadLine.Pieces
import ArwStacks.GreenBasic
import ArwStacks.TerminalLawARW
import ArwStacks.BNet
import ArwPoint.ArrowPush
import ArwPoint.JumpsLeWalk
import ArwPoint.WalkMgf
import ArwPoint.PieceWalkConc
import ArwPoint.StackPattern
import ArwPoint.FillAbelian
import ArwPoint.FillShift
import ArwPoint.PieceHigh
import HighDim.Ident.P3

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim

namespace SpreadLine

/-- **L4a.** The number of visits of the walks to a site of a cube is concentrated. -/
theorem walkConcAll_holds : WalkConcAll :=
  PieceWalkConc_holds WalkMgf_holds GreenBasic_holds

/-- **L4b.** The parities of the visit counts. -/
theorem parityPiece_holds : ParityPiece :=
  fun conc => ParityPiece_holds conc StackPattern_holds

/-- **L4c.** `p:high` for the walk. -/
theorem highWalk_holds : HighWalk := by
  intro conc d _ hd lam hlam
  have high : HighARW := PieceHigh_holds conc WalkMgf_holds ArrowPush_holds JumpsLeWalk_holds
    FillAbelian_holds FillShift_holds StackPattern_holds GreenBasic_holds
    (fun d _ V => TerminalLawARW_holds (gridNet d V)) GridNetWalk_holds
  obtain ⟨c, hc, C4, C5, h⟩ := high d hd
  exact ⟨c, hc, C4, C5, fun n hn z hh E k hk => h lam hlam n hn z hh E k hk⟩

end SpreadLine
