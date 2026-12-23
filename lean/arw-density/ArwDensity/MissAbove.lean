import ArwDensity.LossBelow
import ArwDensity.OdoExchange
import ArwDensity.OdoMeas
import ArwDensity.MoveLawSpec
import ArwDensity.FirstStep
import ArwDensity.ReachStep
import ArwDensity.BoxOdo
import ArwDensity.BoxPush
import ArwDensity.StackProb
import ArwDensity.MissReach
import ArwDensity.OdoVMeas
import ArwDensity.OdoShift
import ArwDensity.ZeroOne
import ArwDensity.JumpsOften
import ArwDensity.Conservation
import ArwDensity.PropagateStep
import ArwDensity.NbrGen

/-!
Above the threshold `rhoC` the origin of a large box receives a particle with probability close to
one: the sixteen parts of `MissPieces` put together.
-/

namespace ArwDensity

theorem missAbove_holds (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) : MissAbove d lam :=
  missAbove_of_parts lossOfFixates_holds odoExchange_holds odoMeas_holds moveLawSpec_holds
    firstStep_holds reachStep_holds boxOdo_holds boxPush_holds stackProb_holds missReach_holds
    odoVMeas_holds odoShift_holds zeroOne_holds jumpsOften_holds conservation_holds
    propagateStep_holds nbrGen_holds d lam hd hlam

end ArwDensity
