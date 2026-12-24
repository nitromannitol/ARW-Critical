/-
Activated random walk: the density is the critical density, and the last block
of the spread theorem, for every `d ≥ 1`. Each proof is the public one for `d ≥ 2`, whose
statement now has `1 ≤ d`.
-/
import SpreadLine.Forms
import ArwPoint.PieceRhoEq
import ArwStacks.TerminalLawARW
import ArwStacks.BNet
import ArwDensity.DensityConjectureFinal
import Spread.P1
import Spread.P9
import Spread.P10
import Spread.P11
import Spread.P15

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace SpreadLine

theorem rhoEqARWAll_holds : RhoEqARWAll :=
  PieceRhoEq_holds (fun d _ V => TerminalLawARW_holds (gridNet d V)) GridNetWalk_holds
    fun d lam hd hlam => (density_conjecture_holds d lam hd hlam).2.2.1

theorem ballTransferAll_holds : BallTransferAll := ArwSpread.BallTransfer_holds

theorem boxTailAll_holds : BoxTailAll := ArwSpread.BoxTail_holds

theorem tailZdAll_holds : TailZdAll := ArwSpread.TailZd_holds

theorem momentsAll_holds : MomentsAll := ArwSpread.Moments_holds

theorem confinementAssemblyAll_holds : ConfinementAssemblyAll :=
  ArwSpread.ConfinementAssembly_holds

end SpreadLine
