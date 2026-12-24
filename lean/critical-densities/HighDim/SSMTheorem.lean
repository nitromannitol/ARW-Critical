/-
The expansion of the critical density of the driven sandpile to every finite order, with its
coefficients through the second order, from the proved pieces.
-/
import HighDim.SSMRoot
import HighDim.SSMTilt
import HighDim.SSMSmooth
import HighDim.SSMCutB
import HighDim.SSMLevel
import HighDim.SSMZero
import HighDim.SSMEntropy
import HighDim.SSMSupportB
import HighDim.SSMInvariance
import HighDim.SSMDecompB
import HighDim.SSMPolyB
import HighDim.SSMEdgeTwo
import HighDim.SSMEdgeThree
import HighDim.SSMPathTwo
import HighDim.SSMPathFour
import HighDim.SSMPathB
import HighDim.SSMSquare
import HighDim.SSMLow

namespace ArwHighDim

/-- The expansion for the driven sandpile, with no hypothesis left. -/
theorem drivenSSMExpansion_holds : DrivenSSMExpansion :=
  driven_ssm
    SSMTilt_holds SmoothSSM_holds cutB_holds LevelB_holds ZeroFrom_holds EntropyB_holds
    SupportB_holds InvarianceB_holds DecompB_holds polyB_holds EdgeTwoSSM_holds
    EdgeThreeSSM_holds PathTwoSSM_holds PathFourSSM_holds PathB_holds CycleSSM_holds
    LowB_holds

end ArwHighDim
