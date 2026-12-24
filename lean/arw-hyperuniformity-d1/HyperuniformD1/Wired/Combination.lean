import HyperuniformD1.Wired.Assembly
import HyperuniformD1.Wired.ExponentBelowHalf
import HyperuniformD1.LimitFamily.Monotonicity
import HyperuniformD1.LimitFamily.Measurability
import HyperuniformD1.LimitFamily.OneCut
import HyperuniformD1.LimitFamily.OneSidedComparison
import HyperuniformD1.LimitFamily.CutTightness
import HyperuniformD1.LimitFamily.IncreaseBound
import HyperuniformD1.LimitFamily.Anchor
import HyperuniformD1.LimitFamily.TwoAnchors
import HyperuniformD1.LimitFamily.Oscillation
import HyperuniformD1.LimitFamily.DiscreteMeasurable
import HyperuniformD1.LimitFamily.DiscreteTight
import HyperuniformD1.LimitFamily.SubsequenceCopies
import HyperuniformD1.LimitFamily.SmallIncreases
import HyperuniformD1.LimitFamily.RationalValues
import HyperuniformD1.LimitFamily.Semicontinuity
import HyperuniformD1.LimitFamily.Continuity
import HyperuniformD1.LimitFamily.ContinuityInProbability
import HyperuniformD1.LimitFamily.Independence
import HyperuniformD1.LimitFamily.Translation
import HyperuniformD1.LimitFamily.AnyPhase
import HyperuniformD1.LimitFamily.ShortPortion
import HyperuniformD1.LimitFamily.ChangingEnds
import HyperuniformD1.LimitFamily.SpatialShift
import HyperuniformD1.LimitFamily.NormContinuity
import HyperuniformD1.LimitFamily.LimitMoments
import HyperuniformD1.LimitFamily.ResidualTails
import HyperuniformD1.LimitFamily.NormConvergence
import HyperuniformD1.LimitFamily.FirstCrossing
import HyperuniformD1.LimitFamily.CutSumLimits
import HyperuniformD1.LimitFamily.ExceptionalSetMeasurable
import HyperuniformD1.LimitFamily.LevelZero
import HyperuniformD1.LimitFamily.CutInputLimit
import HyperuniformD1.LimitFamily.CutFluxLimit
import HyperuniformD1.LimitFamily.LimitCutIdentity
import HyperuniformD1.LimitFamily.CutConvergence
import HyperuniformD1.LimitFamily.UniformSmallness
import HyperuniformD1.LimitFamily.NormAtOne
import HyperuniformD1.LimitFamily.NonDeterministic
import HyperuniformD1.FirstBound.SolAE
import HyperuniformD1.FirstBound.Pinned
import HyperuniformD1.FirstBound.Meas
import HyperuniformD1.FirstBound.Mono
import HyperuniformD1.FirstBound.Restriction
import HyperuniformD1.FirstBound.Glue
import HyperuniformD1.FirstBound.Translate
import HyperuniformD1.FirstBound.Zero
import HyperuniformD1.FirstBound.TreeProb
import HyperuniformD1.FirstBound.TreeSelected
import HyperuniformD1.FirstBound.Sampler
import HyperuniformD1.FirstBound.ZeroJoint
import HyperuniformD1.FirstBound.WalkMaps
import HyperuniformD1.FirstBound.WalkChange
import HyperuniformD1.FirstBound.WalkMGF
import HyperuniformD1.FirstBound.Hoeffding
import HyperuniformD1.FirstBound.Bernstein
import HyperuniformD1.FirstBound.CoarseTree
import HyperuniformD1.FirstBound.CoarseLeft
import HyperuniformD1.FirstBound.Coarse
import HyperuniformD1.FirstBound.SourceChange
import HyperuniformD1.FirstBound.OneSide
import HyperuniformD1.FirstBound.MoveBox
import HyperuniformD1.FirstBound.SmallLengths
import HyperuniformD1.FirstBound.Anchors
import HyperuniformD1.FirstBound.DetStep
import HyperuniformD1.FirstBound.OriginStep
import HyperuniformD1.FirstBound.Uniform
import HyperuniformD1.FirstBound.Records
import HyperuniformD1.FirstBound.BoxesLocated
import HyperuniformD1.FirstBound.BoxesSup
import HyperuniformD1.FirstBound.Linear
import HyperuniformD1.FirstBound.Strong
import HyperuniformD1.FirstBound.AvgSandwich
import HyperuniformD1.FirstBound.Average
import HyperuniformD1.FirstBound.Reveal
import HyperuniformD1.FirstBound.StepRight
import HyperuniformD1.FirstBound.StepLeft
import HyperuniformD1.FirstBound.VarRight
import HyperuniformD1.FirstBound.VarLeft
import HyperuniformD1.FirstBound.VarSmall
import HyperuniformD1.FirstBound.NoRecord
import HyperuniformD1.FirstBound.BackArrow
import HyperuniformD1.FirstBound.EmptyHalf
import HyperuniformD1.FirstBound.Count
import HyperuniformD1.FirstBound.Product
import HyperuniformD1.FirstBound.RestrictLimit
import HyperuniformD1.FirstBound.RestrictFinite
import HyperuniformD1.FirstBound.Density
import HyperuniformD1.FirstBound.Conclusion
import HyperuniformD1.Balanced.ShiftId
import HyperuniformD1.Balanced.ShiftLaw
import HyperuniformD1.Balanced.ShiftTail
import HyperuniformD1.Balanced.WalkAll
import HyperuniformD1.Balanced.ChangeOrigins
import HyperuniformD1.Balanced.PhaseChange
import HyperuniformD1.Balanced.NeedCount
import HyperuniformD1.Balanced.NeedRestriction
import HyperuniformD1.Balanced.NeedReturn
import HyperuniformD1.Balanced.ZeroExit
import HyperuniformD1.Balanced.CritTail
import HyperuniformD1.Balanced.TailMoment
import HyperuniformD1.Balanced.CritOne
import HyperuniformD1.Balanced.ErrBound
import HyperuniformD1.Balanced.NormAttain
import HyperuniformD1.Balanced.RecordAnalysis
import HyperuniformD1.Balanced.RecordsExist
import HyperuniformD1.Balanced.RecordsScaleHyp
import HyperuniformD1.Balanced.RecordsRate
import HyperuniformD1.Balanced.Move
import HyperuniformD1.Balanced.AnchorGrid
import HyperuniformD1.Balanced.Step
import HyperuniformD1.Balanced.SmallOrigin
import HyperuniformD1.Balanced.BoxBound
import HyperuniformD1.Balanced.LinearGlue
import HyperuniformD1.Balanced.CutLoc
import HyperuniformD1.Balanced.PieceSup
import HyperuniformD1.Balanced.PieceIndep
import HyperuniformD1.Balanced.Moment
import HyperuniformD1.Balanced.EndSign
import HyperuniformD1.Balanced.Gap
import HyperuniformD1.Balanced.Shoot
import HyperuniformD1.Balanced.ZeroCount
import HyperuniformD1.Balanced.CritTwo
import HyperuniformD1.Maps.Measurability
import HyperuniformD1.Maps.OfLimitFamily
import HyperuniformD1.Maps.Determinacy
import HyperuniformD1.Maps.Union
import HyperuniformD1.Maps.ProductLaw
import HyperuniformD1.Paths.GapCoupling
import HyperuniformD1.Paths.ResponseUnit
import HyperuniformD1.Paths.Base
import HyperuniformD1.Paths.Tail
import HyperuniformD1.Paths.CutValues
import HyperuniformD1.Paths.Dyadic
import HyperuniformD1.Paths.PathExtend
import HyperuniformD1.Paths.GlueUp
import HyperuniformD1.Paths.Macro
import HyperuniformD1.Paths.Micro
import HyperuniformD1.Paths.Bisect
import HyperuniformD1.Paths.LimitCoupling
import HyperuniformD1.Paths.Sep
import HyperuniformD1.Paths.High
import HyperuniformD1.Paths.Loss
import HyperuniformD1.Paths.Net
import HyperuniformD1.Paths.Positive
import HyperuniformD1.Paths.Reflect
import HyperuniformD1.Lengths.Dsize
import HyperuniformD1.Lengths.UnitFun
import HyperuniformD1.Lengths.NewScales
import HyperuniformD1.Lengths.SameLaw
import HyperuniformD1.Lengths.Upgrade
import HyperuniformD1.Lengths.RescaleLimit
import HyperuniformD1.Lengths.Nonzero
import HyperuniformD1.Lengths.Split
import HyperuniformD1.Lengths.Descent
import HyperuniformD1.Lengths.Freq
import HyperuniformD1.Lengths.Pulses
import HyperuniformD1.RunningMaxima.Reflect
import HyperuniformD1.RunningMaxima.Up
import HyperuniformD1.RunningMaxima.Tiny
import HyperuniformD1.RunningMaxima.Many
import HyperuniformD1.RunningMaxima.Steps
import HyperuniformD1.RunningMaxima.AlongNodes
import HyperuniformD1.RunningMaxima.AlongClose
import HyperuniformD1.RunningMaxima.TailCond
import HyperuniformD1.RunningMaxima.Jset
import HyperuniformD1.RunningMaxima.Outer
import HyperuniformD1.RunningMaxima.Success
import HyperuniformD1.RunningMaxima.Upper
import HyperuniformD1.RunningMaxima.Lower
import HyperuniformD1.RunningMaxima.CountRep
import HyperuniformD1.RunningMaxima.CountTrial
import HyperuniformD1.RunningMaxima.End
import HyperuniformD1.RunningMaxima.Analytic
import HyperuniformD1.RunningMaxima.TransferIncrease
import HyperuniformD1.RunningMaxima.TransferRecords
import HyperuniformD1.RunningMaxima.Cross
import HyperuniformD1.Variance.Steps
import HyperuniformD1.Variance.LawsFields
import HyperuniformD1.Variance.LawPaths
import HyperuniformD1.Variance.StripCorner
import HyperuniformD1.Variance.StripSquare
import HyperuniformD1.Variance.StripCouple
import HyperuniformD1.Variance.StripLimit
import HyperuniformD1.Variance.Orient
import HyperuniformD1.Variance.Sum
import HyperuniformD1.Variance.Rough
import HyperuniformD1.Variance.MaxWindow
import HyperuniformD1.Variance.MaxFormula
import HyperuniformD1.Variance.AgreeWeight
import HyperuniformD1.Variance.AgreeClose
import HyperuniformD1.Variance.Small
import HyperuniformD1.Wired.Uniqueness
import HyperuniformD1.Wired.LimitExists
import HyperuniformD1.Wired.TailOnInterval
import HyperuniformD1.Wired.FiniteDomains
import HyperuniformD1.Wired.VarianceFromTail

/-! Theorems 1.1 and 1.2 from one remaining hypothesis, the paths at rational numbers. -/

namespace ArwHyper.Wired

theorem wired_open
    (ratPaths : Paths.RatPathsPiece) :
    LimitTheorem ∧ FirstBound ∧ CritTwoAll ∧ FluctTheorem := by
  obtain ⟨small, zero, ret, first, two⟩ := small_all
    L1a_holds L1b_holds L2a_holds L2b_holds L2c_holds L3_holds L4a_holds L4b_holds L4c_holds
    L5a_holds L5a2_holds L5b_holds L6a_holds L6b_holds L6b2_holds L6c_holds L6d_holds L7a_holds
    L7b_holds AnyPhaseStmt_holds L8b1_holds L8b2_holds ShiftSpaceStmt_holds L9a_holds L9b_holds
    L9c_holds L9d_holds L10a1_holds L10a2_holds L10b0_holds L10b_holds L10c1a_holds L10c1b_holds
    L10c2_holds L10c3_holds L11a_holds L11b_holds L11c_holds P1_SolAE_holds P1_Pinned_holds
    P1_Meas_holds P1_Mono_holds P1_Restriction_holds P1_Glue_holds P1_Translate_holds
    P1_Zero_holds P1_TreeProb_holds P1_TreeSelected_holds P1_Sampler_holds P1_ZeroJoint_holds
    P1_WalkMaps_holds P1_WalkChange_holds P1_WalkMGF_holds P1_Hoeffding_holds P1_Bernstein_holds
    P1_CoarseTree_holds P1_CoarseLeft_holds P1_Coarse_holds P1_SourceChange_holds
    P1_OneSide_holds P1_MoveBox_holds P1_SmallLengths_holds P1_Anchors_holds P1_DetStep_holds
    P1_OriginStep_holds P1_Uniform_holds P1_Records_holds P1_BoxesLocated_holds P1_BoxesSup_holds
    P1_Linear_holds P1_Strong_holds P1_AvgSandwich_holds P1_Average_holds P1_Reveal_holds
    P1_StepRight_holds P1_StepLeft_holds P1_VarRight_holds P1_VarLeft_holds P1_VarSmall_holds
    P1_NoRecord_holds P1_BackArrow_holds P1_EmptyHalf_holds P1_Count_holds P1_Product_holds
    P1_RestrictLimit_holds P1_RestrictFinite_holds P1_Density_holds P1_FirstBound_holds
    ShiftId_holds ShiftLaw_holds ShiftTail_holds WalkAllStmt_holds ChangeOriginsStmt_holds
    PhaseChangeStmt_holds NeedCountStmt_holds NeedRestrictionStmt_holds NeedReturnStmt_holds
    ZeroExitStmt_holds CritTailStmt_holds TailMomentStmt_holds CritOneStmt_holds
    ErrBoundStmt_holds NormAttainStmt_holds RecordAnalysisStmt_holds RecordsExistStmt_holds
    RecordsScaleHypStmt_holds RecordsRateStmt_holds MoveStmt_holds AnchorGridStmt_holds
    StepStmt_holds SmallOriginStmt_holds BoxBoundStmt_holds LinearGlueStmt_holds CutLocStmt_holds
    PieceSupStmt_holds PieceIndepStmt_holds MomentStmt_holds EndSignStmt_holds GapStmt_holds
    ShootStmt_holds ZeroCountStmt_holds CritTwoStmt_holds Maps.A1_holds Maps.A2_holds
    Maps.A3_holds Maps.A4_holds Maps.A5_holds Paths.GapCouplingPiece_holds Paths.QStmt_holds
    Paths.BasePiece_holds Paths.TailPiece_holds Paths.CutValuesStmt_holds Paths.DyadicStmt_holds
    ratPaths Paths.PathExtendPiece_holds Paths.GlueUpPiece_holds Paths.MacroPiece_holds
    Paths.MicroPiece_holds Paths.BisectPiece_holds Paths.LimitCouplingPiece_holds
    Paths.SepPiece_holds Paths.HighStmt_holds Paths.LossStmt_holds Paths.NetStmt_holds
    Paths.PositivePiece_holds Paths.ReflectStmt_holds Lengths.DsizePiece_holds
        Lengths.UnitFunStmt_holds
    Lengths.NewScalesPiece_holds Lengths.SameLawPiece_holds Lengths.UpgradePiece_holds
    Lengths.RescaleLimitPiece_holds Lengths.NonzeroPiece_holds Lengths.SplitPiece_holds
    Lengths.DescentPiece_holds Lengths.FreqStmt_holds Lengths.PulsesPiece_holds
        RunningMaxima.ReflectPiece_holds
    RunningMaxima.UpPiece_holds RunningMaxima.TinyPiece_holds RunningMaxima.ManyPiece_holds
    (RunningMaxima.alongPiece_of_halves RunningMaxima.AlongNodesPiece_holds
        RunningMaxima.AlongClosePiece_holds)
    RunningMaxima.TailCondPiece_holds RunningMaxima.JsetPiece_holds RunningMaxima.OuterPiece_holds
        RunningMaxima.SuccessPiece_holds
    RunningMaxima.UpperPiece_holds RunningMaxima.LowerPiece_holds
    (RunningMaxima.countPiece_of_halves RunningMaxima.CountRepPiece_holds
        RunningMaxima.CountTrialPiece_holds)
    RunningMaxima.EndPiece_holds RunningMaxima.AnalyticPiece_holds
        RunningMaxima.TransferIncreasePiece_holds
    RunningMaxima.TransferRecordsPiece_holds RunningMaxima.CrossPiece_holds
    (Variance.lawsPiece_of_parts Variance.LawsFieldsPiece_holds Variance.LawPathsPiece_holds)
    (Variance.stripPiece_of_parts Variance.StripCornerPiece_holds Variance.StripSquarePiece_holds
        Variance.StripCouplePiece_holds Variance.StripLimitPiece_holds)
    Variance.OrientPiece_holds Variance.SumPiece_holds Variance.RoughPiece_holds
    (Variance.maxPiece_of_parts Variance.MaxWindowPiece_holds Variance.MaxFormulaPiece_holds)
    (Variance.agreePiece_of_parts Variance.AgreeWeightPiece_holds Variance.AgreeClosePiece_holds)
    Variance.SmallPiece_holds
  exact wired_of small zero ret first two UniqueStmt_holds LimitStmt_holds CritTwoLineStmt_holds
      AllDomains_holds VarStmt_holds

end ArwHyper.Wired
