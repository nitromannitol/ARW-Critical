/-
The first half of the point source: every block of `RootA.lean`, with no hypothesis left.
-/
import ArwPoint.RootA
import ArwDensity.DensityConjectureFinal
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
import ArwPoint.ArrowMax
import ArwPoint.PiecePhi
import ArwPoint.PieceDirLp
import ArwPoint.FreeLine
import ArwPoint.PieceKilledLine
import ArwPoint.LineSurvival
import ArwPoint.ProductGreen
import ArwPoint.PieceGradGreen
import ArwPoint.PieceDirBound
import ArwPoint.StepDirProb
import ArwPoint.PieceFluct
import ArwPoint.PieceRhoEq

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

/-- The thinning of the instructions, the domination and the concentration of the visits. -/
theorem blockS2_holds : ArrowPush ∧ JumpsLeWalk ∧ WalkConc :=
  blockS2 GreenBasic_holds ArrowPush_holds JumpsLeWalk_holds WalkMgf_holds PieceWalkConc_holds

theorem walkConc_holds : WalkConc := blockS2_holds.2.2

/-- High density leaves the cube. -/
theorem highARW_holds : HighARW :=
  blockS6 GreenBasic_holds (fun d _ V => TerminalLawARW_holds (gridNet d V)) GridNetWalk_holds
    ArrowPush_holds JumpsLeWalk_holds WalkMgf_holds PieceWalkConc_holds StackPattern_holds
    FillAbelian_holds FillShift_holds PieceHigh_holds

/-- The direction noise. -/
theorem blockS7_holds :
    GradGreen ∧ PhiTail ∧ DirLpProb ∧ DirLpBound ∧ StepDirProb ∧ FluctDirProb :=
  blockS7 ArrowMax_holds PiecePhi_holds PieceDirLp_holds FreeLine_holds PieceKilledLine_holds
    LineSurvival_holds ProductGreen_holds PieceGradGreen_holds PieceDirBound_holds
    StepDirProb_holds PieceFluct_holds

/-- The density of the stationary chains is the critical density. -/
theorem rhoEqARW_holds : RhoEqARW :=
  blockS10 (fun d _ V => TerminalLawARW_holds (gridNet d V)) GridNetWalk_holds
    (fun d lam hd hlam => (density_conjecture_holds d lam hd hlam).2.2.1) PieceRhoEq_holds

end ArwPoint
