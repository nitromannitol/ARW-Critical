/-
The end of the block on the single seed and survival: its four end statements from its pieces and
the proved statements on the tree and on the model. Every hypothesis is a piece of this block.

Every piece is used; nothing about a piece is proved here.
-/
import LongRange.StageBSeedParts
import LongRange.Tree.OperatorPiece
import LongRange.Tree.OrderPiece
import LongRange.Tree.RankPiece
import LongRange.Tree.SpectrumPiece
import LongRange.Tree.GammaRootPiece
import LongRange.Tree.PerturbPiece
import LongRange.Tree.CritPiece
import LongRange.Model.WalkBoundPiece
import LongRange.Model.GapLawPiece
import LongRange.Model.FiniteRangePiece
import LongRange.WalkMassPiece

namespace ArwLongrange
namespace StageB

theorem seedEnds_of_pieces
    (coincidenceP : CoincidencePiece) (shellP : ShellPiece) (nuwP : NuWPiece)
    (coupleP : CoupleStep) (actual : ActualPiece) (equation : EquationPiece) (linkP : LinkStep)
    (smallqP : SmallQStep) (projectP : ProjectStep) (seedP : SeedStep) (localP : LocalStep)
    (openP : OpenStep)
    (component : ComponentPiece) (splitP : SplitStepPiece) (boxReadP : BoxReadPiece)
    (boxOrderP : BoxOrderPiece) (boxLegal : BoxLegalPiece) (coarseP : CoarseAsmPiece)
    (connect : ConnectPiece) (base : BaseCubePiece) (cubeP : CubeStepPiece)
    (percolateP : PercolatePiece) (lowerP : SurvivalLowerPiece)
    (laplaceP : LaplaceStep) (continuity : ContinuityPiece) (rangeP : RangeStep)
    (tailP : TailAtRootPiece) (upperP : SurvivalUpperPiece) (thresholdP : ThresholdUpperPiece) :
    TailAtRoot ∧ SurvivalLower ∧ SurvivalUpper ∧ ThresholdUpper := by
  have coinc := coincidenceP WalkBoundPiece_holds
  have shell := shellP WalkMassPiece_holds
  have nuw := nuwP OperatorPiece_holds RankPiece_holds
  have couple := coupleP coinc
  have link := linkP OrderPiece_holds equation
  have smallq := smallqP OrderPiece_holds equation
  have project := projectP OperatorPiece_holds OrderPiece_holds equation smallq
  have seed := seedP OperatorPiece_holds OrderPiece_holds equation project nuw
  have loc := localP couple link seed shell SpectrumPiece_holds GammaRootPiece_holds
    PerturbPiece_holds CritPiece_holds
  have split := splitP component
  have opens := openP split loc
  have boxRead := boxReadP GapLawPiece_holds split
  have coarse := coarseP (boxOrderP boxRead) boxLegal
  have cube := cubeP connect
  have percolation := percolateP connect base cube
  have lower := lowerP opens coarse percolation
  have laplace := laplaceP couple actual link project nuw OperatorPiece_holds OrderPiece_holds
    SpectrumPiece_holds GammaRootPiece_holds CritPiece_holds
  have range := rangeP FiniteRangePiece_holds couple actual coinc
  have tail := tailP laplace continuity range
  exact ⟨tail, lower, upperP tail, thresholdP lower CritPiece_holds⟩

end StageB
end ArwLongrange
