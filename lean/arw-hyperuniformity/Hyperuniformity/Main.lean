/-
The four statements of the lower bound for the variance (LowerStatements.lean): the limit of the wired
laws exists, its variance in the cube of side `L` is at least a constant times `L ^ d / loss d L`,
it is not hyperuniform, and in dimension five and above the variance is not `o (L ^ d)`.
-/
import Hyperuniformity.Targets
import Hyperuniformity.Cemetery
import Hyperuniformity.ColumnIsMop
import Hyperuniformity.ConePi
import Hyperuniformity.CovMoments
import Hyperuniformity.Dual
import Hyperuniformity.ExitStep
import Hyperuniformity.Final
import Hyperuniformity.FirstIneq
import Hyperuniformity.ForcedIdentity
import Hyperuniformity.ForcedPast
import Hyperuniformity.Gain
import Hyperuniformity.Iter
import Hyperuniformity.LatticeSums
import Hyperuniformity.LePath
import Hyperuniformity.Link
import Hyperuniformity.MeanLower
import Hyperuniformity.MeanUpper
import Hyperuniformity.Miss
import Hyperuniformity.NoReturn
import Hyperuniformity.PenaltyAll
import Hyperuniformity.PenaltyNeg
import Hyperuniformity.Cubes
import Hyperuniformity.Limit
import Hyperuniformity.TimeZero
import Hyperuniformity.PrPenaltyN4
import Hyperuniformity.PushForward
import Hyperuniformity.PushInverse
import Hyperuniformity.PushMeasure
import Hyperuniformity.PushOnto
import Hyperuniformity.Ratio
import Hyperuniformity.ResponseBound
import Hyperuniformity.ResponseByReward
import Hyperuniformity.RestrictedBound
import Hyperuniformity.RewardCone
import Hyperuniformity.RunMean
import Hyperuniformity.RunReads
import Hyperuniformity.Score
import Hyperuniformity.ShiftedTest
import Hyperuniformity.Telescope
import Hyperuniformity.TransformBound
import Hyperuniformity.Twice
import Hyperuniformity.TwoChoices
import Hyperuniformity.UndoAssembly
import Hyperuniformity.WlawBasic

namespace ArwLower

/-- The four theorems. -/
theorem lower_main :
    LimitExists ∧ VarianceLowerBound ∧ NotHyperuniform ∧ NotLittleO :=
  root_of_44 PieceTimeZero_holds pieceL1_holds pieceL3a_holds pieceL3b_holds pieceL4_holds
    PieceForced_holds PieceU1_holds pieceU2_holds pieceU3_holds pieceU4_holds pieceU5_holds
    PieceU6_holds pieceU7_holds PieceCemetery_holds PieceDual_holds PieceConePi_holds
    PieceTwice_holds PieceGain_holds pI4_holds pieceI5_holds pieceRatio_holds pP1_holds pP2_holds
    PieceExit_holds CovMoments_holds pC2_holds pC3_holds pM1_holds pM2_holds pM3_holds pN1_holds
    pN2_holds pN3_holds pN4_holds PieceSums_holds pT1_holds pT2_holds PieceMiss_holds pR1_holds
    pR2_holds PieceReward_holds pH_holds pieceLimit PieceCubes_holds

end ArwLower
