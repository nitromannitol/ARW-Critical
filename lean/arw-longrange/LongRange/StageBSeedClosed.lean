/-
The four end statements of the block on the single seed and survival, with no hypothesis.
-/
import LongRange.StageBSeedEnd
import LongRange.Seed.CoincidencePiece
import LongRange.Seed.ShellPiece
import LongRange.Seed.NuWPiece
import LongRange.Seed.CoupleStep
import LongRange.Seed.ActualPiece
import LongRange.Seed.EquationPiece
import LongRange.Seed.LinkExplorePiece
import LongRange.Seed.LinkStatePiece
import LongRange.Seed.LinkLimitPiece
import LongRange.Seed.SmallQStep
import LongRange.Seed.ProjectStep
import LongRange.Seed.SeedStep
import LongRange.Seed.LocalStep
import LongRange.Seed.OpenStep
import LongRange.Seed.ComponentPiece
import LongRange.Seed.SplitStepPiece
import LongRange.Seed.BoxReadPiece
import LongRange.Seed.BoxOrderPiece
import LongRange.Seed.BoxLegalPiece
import LongRange.Seed.CoarseAsmPiece
import LongRange.Seed.ConnectPiece
import LongRange.Seed.BaseCubePiece
import LongRange.Seed.CubeStepPiece
import LongRange.Seed.PercolatePiece
import LongRange.Seed.SurvivalLowerPiece
import LongRange.Seed.LaplaceStep
import LongRange.Seed.ContinuityPiece
import LongRange.Seed.RangeStep
import LongRange.Seed.TailAtRootPiece
import LongRange.Seed.SurvivalUpperPiece
import LongRange.Seed.ThresholdUpperPiece

set_option autoImplicit false

namespace ArwLongrange
namespace StageB

/-- The ends of the block: the tail at the root, the lower and the upper bound for survival, and the
upper bound on the threshold. -/
def SeedEnds : Prop := TailAtRoot ∧ SurvivalLower ∧ SurvivalUpper ∧ ThresholdUpper

theorem SeedEnds_holds : SeedEnds :=
  seedEnds_of_pieces CoincidencePiece_holds ShellPiece_holds NuWPiece_holds CoupleStep_holds
    ActualPiece_holds EquationPiece_holds
    (linkStep_of_parts LinkExplorePiece_holds LinkStatePiece_holds LinkLimitPiece_holds)
    SmallQStep_holds ProjectStep_holds SeedStep_holds LocalStep_holds OpenStep_holds
    ComponentPiece_holds SplitStepPiece_holds BoxReadPiece_holds BoxOrderPiece_holds
    BoxLegalPiece_holds CoarseAsmPiece_holds ConnectPiece_holds BaseCubePiece_holds
    CubeStepPiece_holds PercolatePiece_holds SurvivalLowerPiece_holds LaplaceStep_holds
    ContinuityPiece_holds RangeStep_holds TailAtRootPiece_holds SurvivalUpperPiece_holds
    ThresholdUpperPiece_holds

end StageB
end ArwLongrange
