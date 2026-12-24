import LongRange.Bridge.BridgeChainPiece
import LongRange.Model.TorusLawPiece
import LongRange.Model.WalkTorusPiece
import LongRange.StageBBridgeClosed
import LongRange.StageBReleaseCalc
import LongRange.StageBReleaseFirst
import LongRange.StageBReleaseHeld
import LongRange.StageBReleasePoly
import LongRange.StageBReleaseQueue
import LongRange.StageBReleaseRoot
import LongRange.StageBReleaseSecond
import LongRange.StageBReleaseStep
import LongRange.StageBReleaseSupport
import LongRange.StageBReleaseWalk
import LongRange.StageBStepOneEndTorus
import LongRange.WalkMassPiece
import LongRange.StepOne.Half
import LongRange.StepOne.HalfReroute
import LongRange.StepOne.HeldLe
import LongRange.StepOne.LateLe
import LongRange.StepOne.Link
import LongRange.StepOne.Nearby
import LongRange.StepOne.StabMassAt
import LongRange.StepOne.StabMonoAt
import LongRange.StepOne.StabNest
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.ValMono
import LongRange.Release.CubeCoefPiece
import LongRange.Release.CubeMeanPiece
import LongRange.Release.CubeMonoPiece
import LongRange.Release.CyclePiece
import LongRange.Release.DBoundPiece
import LongRange.Release.ErrCentredPiece
import LongRange.Release.ErrHeldPiece
import LongRange.Release.FirstCoefAsmPiece
import LongRange.Release.FirstDomPiece
import LongRange.Release.FirstErrPiece
import LongRange.Release.FirstFactsPiece
import LongRange.Release.FirstPathPiece
import LongRange.Release.FirstReleaseSumPiece
import LongRange.Release.FirstRootPiece
import LongRange.Release.GraftRowPiece
import LongRange.Release.GrowPiece
import LongRange.Release.HeldLinkPiece
import LongRange.Release.HeldMeanPiece
import LongRange.Release.InterpPiece
import LongRange.Release.KernelPiece
import LongRange.Release.LevelOnePiece
import LongRange.Release.LevelTwoPiece
import LongRange.Release.LowAsmPiece
import LongRange.Release.LowPathPiece
import LongRange.Release.MeanLeadAsmPiece
import LongRange.Release.PairAsmPiece
import LongRange.Release.PathLawPiece
import LongRange.Release.PathOneAsmPiece
import LongRange.Release.PathTwoAsmPiece
import LongRange.Release.PolyAsmPiece
import LongRange.Release.PolyBoundPiece
import LongRange.Release.PolyDegreePiece
import LongRange.Release.PolyShiftPiece
import LongRange.Release.PolyTreePiece
import LongRange.Release.QueueStepPiece
import LongRange.Release.QueueToolsPiece
import LongRange.Release.ReachPiece
import LongRange.Release.RelGainAsmPiece
import LongRange.Release.RelOneAsmPiece
import LongRange.Release.ReleaseCorePiece
import LongRange.Release.ReleaseErrPiece
import LongRange.Release.RuleThreePiece
import LongRange.Release.SecondAsmPiece
import LongRange.Release.SecondLeadPiece
import LongRange.Release.SecondPathPiece
import LongRange.Release.SecondZeroAsmPiece
import LongRange.Release.SiteAsmPiece
import LongRange.Release.SlotAsmPiece
import LongRange.Release.StepDomAsmPiece
import LongRange.Release.StepRowPiece
import LongRange.Release.SubPiece
import LongRange.Release.Sup3TorusPiece
import LongRange.Release.SupportAsmPiece
import LongRange.Release.SupportDegreePiece
import LongRange.Release.TreeCalcPiece
import LongRange.Release.TreeFubiniPiece
import LongRange.Release.TreeNoHitPiece
import LongRange.Release.TreeQueueAsmPiece
import LongRange.Release.TreeReadsPiece
import LongRange.Release.WalkFactsPiece

/-!
# The release block

`ReleaseBlock` with every row of `releaseBlock_of_pieces` supplied by its proof, directly or
through the theorem that combines it from smaller rows.
-/

namespace ArwLongrange
namespace StageB
namespace Release

private theorem stepFacts : TorusStepFacts :=
  TorusStepFacts_of WalkMassPiece_holds WalkTorusPiece_holds ChainPiece_holds

theorem firstErrorTorus_holds : FirstErrorTorus :=
  FirstErrorTorus_of WalkMassPiece_holds stepFacts
    (StepOne.FirstError_of StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds
      StepOne.StabMassAt_holds StepOne.StabMonoAt_holds StepOne.StabNest_holds
      StepOne.Link_holds StepOne.Half_holds StepOne.HalfReroute_holds StepOne.ValMono_holds)

theorem lateNearbyTorus_holds : LateNearbyTorus :=
  LateNearbyTorus_of stepFacts
    (StepOne.LateNearby_of StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds
      StepOne.StabMonoAt_holds StepOne.Nearby_holds StepOne.ValMono_holds)
    (StepOne.FirstError_of StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds
      StepOne.StabMassAt_holds StepOne.StabMonoAt_holds StepOne.StabNest_holds
      StepOne.Link_holds StepOne.Half_holds StepOne.HalfReroute_holds StepOne.ValMono_holds)

theorem lateSumSmall_holds : LateSumSmall :=
  LateSumSmall_of WalkMassPiece_holds WalkTorusPiece_holds stepFacts
    (StepOne.LateSmall_of StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds
      StepOne.StabMassAt_holds StepOne.StabMonoAt_holds StepOne.LateLe_holds)
    (StepOne.FirstError_of StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds
      StepOne.StabMassAt_holds StepOne.StabMonoAt_holds StepOne.StabNest_holds
      StepOne.Link_holds StepOne.Half_holds StepOne.HalfReroute_holds StepOne.ValMono_holds)
    StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds StepOne.StabMassAt_holds
    BridgeEnd_holds TorusLawPiece_holds

/-- The release block, with every row put in. -/
theorem ReleaseBlock_holds : ReleaseBlock :=
  releaseBlock_of_pieces
    ChainPiece_holds SubPiece_holds ReachPiece_holds
    firstErrorTorus_holds lateNearbyTorus_holds lateSumSmall_holds StepOne.HeldLe_holds
    InterpPiece_holds
    (relOne_of_rows HeldLinkPiece_holds HeldMeanPiece_holds ReleaseErrPiece_holds
      ReleaseCorePiece_holds RelOneAsmPiece_holds)
    (relGain_of_rows HeldLinkPiece_holds HeldMeanPiece_holds ReleaseErrPiece_holds
      ReleaseCorePiece_holds RelGainAsmPiece_holds)
    RuleThreePiece_holds (err_of_rows ErrCentredPiece_holds ErrHeldPiece_holds)
    FirstErrPiece_holds DBoundPiece_holds
    (support_of_rows SupportAsmPiece_holds SupportDegreePiece_holds)
    KernelPiece_holds GrowPiece_holds CyclePiece_holds StepRowPiece_holds
    (stepDomPiece_of_rows GraftRowPiece_holds StepDomAsmPiece_holds)
    FirstDomPiece_holds SlotAsmPiece_holds
    (poly_of_rows PolyShiftPiece_holds PolyBoundPiece_holds PolyTreePiece_holds
      PolyDegreePiece_holds PolyAsmPiece_holds
      (treeQueue_of_rows TreeQueueAsmPiece_holds QueueToolsPiece_holds QueueStepPiece_holds)
      TreeFubiniPiece_holds TreeCalcPiece_holds)
    (treeQueue_of_rows TreeQueueAsmPiece_holds QueueToolsPiece_holds QueueStepPiece_holds)
    TreeFubiniPiece_holds TreeReadsPiece_holds TreeNoHitPiece_holds
    CubeCoefPiece_holds CubeMonoPiece_holds
    FirstCoefAsmPiece_holds FirstFactsPiece_holds LevelOnePiece_holds FirstPathPiece_holds
    (meanLead_of_rows MeanLeadAsmPiece_holds WalkFactsPiece_holds PathLawPiece_holds
      CubeMonoPiece_holds)
    (pathOne_of_rows PathOneAsmPiece_holds WalkFactsPiece_holds PathLawPiece_holds)
    (pathTwo_of_rows PathTwoAsmPiece_holds WalkFactsPiece_holds PathLawPiece_holds)
    Sup3TorusPiece_holds PairAsmPiece_holds
    (second_of_rows SecondPathPiece_holds SecondAsmPiece_holds WalkFactsPiece_holds
      PathLawPiece_holds)
    LevelTwoPiece_holds SecondLeadPiece_holds
    (secondZero_of_rows SecondZeroAsmPiece_holds TreeCalcPiece_holds CubeMeanPiece_holds)
    (site_of_rows SiteAsmPiece_holds WalkFactsPiece_holds PathLawPiece_holds)
    (firstReleaseAsm_of_rows FirstRootPiece_holds FirstReleaseSumPiece_holds)
    LowAsmPiece_holds LowPathPiece_holds

end Release
end StageB
end ArwLongrange
