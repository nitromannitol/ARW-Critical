/-
`PileChain`, `DensTheorem` (`t:dens`), `FullTheorem` (`th:full`) and `PolyTheorem` (`co:poly`), with
every step proved. One premise is left: there is a density at which the large intervals
concentrate.
-/
import PairedD1.Tails.Assembly
import PairedD1.Chain.All
import PairedD1.Density.All
import PairedD1.Chain.DensOfB
import PairedD1.Tails.LineBridge
import PairedD1.Tails.TailWindow
import PairedD1.Tails.CountFromBound
import PairedD1.Tails.CentreLimit
import PairedD1.Tails.Doubling
import PairedD1.Tails.DyadicSum
import PairedD1.Tails.EndsFromCentred
import PairedD1.LimitFamily.Monotonicity
import PairedD1.LimitFamily.Measurability
import PairedD1.LimitFamily.OneCut
import PairedD1.LimitFamily.OneSidedComparison
import PairedD1.LimitFamily.CutTightness
import PairedD1.LimitFamily.IncreaseBound
import PairedD1.LimitFamily.Anchor
import PairedD1.LimitFamily.TwoAnchors
import PairedD1.LimitFamily.Oscillation
import PairedD1.LimitFamily.DiscreteMeasurable
import PairedD1.LimitFamily.DiscreteTight
import PairedD1.LimitFamily.SubsequenceCopies
import PairedD1.LimitFamily.SmallIncreases
import PairedD1.LimitFamily.RationalValues
import PairedD1.LimitFamily.Semicontinuity
import PairedD1.LimitFamily.Continuity
import PairedD1.LimitFamily.ContinuityInProbability
import PairedD1.LimitFamily.Independence
import PairedD1.LimitFamily.Translation
import PairedD1.LimitFamily.AnyPhase
import PairedD1.LimitFamily.ShortPortion
import PairedD1.LimitFamily.ChangingEnds
import PairedD1.LimitFamily.SpatialShift
import PairedD1.LimitFamily.NormContinuity
import PairedD1.LimitFamily.LimitMoments
import PairedD1.LimitFamily.ResidualTails
import PairedD1.LimitFamily.NormConvergence
import PairedD1.LimitFamily.FirstCrossing
import PairedD1.LimitFamily.CutSumLimits
import PairedD1.LimitFamily.ExceptionalSetMeasurable
import PairedD1.LimitFamily.LevelZero
import PairedD1.LimitFamily.CutInputLimit
import PairedD1.LimitFamily.CutFluxLimit
import PairedD1.LimitFamily.LimitCutIdentity
import PairedD1.LimitFamily.CutConvergence
import PairedD1.LimitFamily.UniformSmallness
import PairedD1.LimitFamily.NormAtOne
import PairedD1.LimitFamily.NonDeterministic
import PairedD1.FirstBound.SolAE
import PairedD1.FirstBound.Pinned
import PairedD1.FirstBound.Meas
import PairedD1.FirstBound.Mono
import PairedD1.FirstBound.Restriction
import PairedD1.FirstBound.Glue
import PairedD1.FirstBound.Translate
import PairedD1.FirstBound.Zero
import PairedD1.FirstBound.TreeProb
import PairedD1.FirstBound.TreeSelected
import PairedD1.FirstBound.Sampler
import PairedD1.FirstBound.ZeroJoint
import PairedD1.FirstBound.WalkMaps
import PairedD1.FirstBound.WalkChange
import PairedD1.FirstBound.WalkMGF
import PairedD1.FirstBound.Hoeffding
import PairedD1.FirstBound.Bernstein
import PairedD1.FirstBound.CoarseTree
import PairedD1.FirstBound.CoarseLeft
import PairedD1.FirstBound.Coarse
import PairedD1.FirstBound.SourceChange
import PairedD1.FirstBound.OneSide
import PairedD1.FirstBound.MoveBox
import PairedD1.FirstBound.SmallLengths
import PairedD1.FirstBound.Anchors
import PairedD1.FirstBound.DetStep
import PairedD1.FirstBound.OriginStep
import PairedD1.FirstBound.Uniform
import PairedD1.FirstBound.Records
import PairedD1.FirstBound.BoxesLocated
import PairedD1.FirstBound.BoxesSup
import PairedD1.FirstBound.Linear
import PairedD1.FirstBound.Strong
import PairedD1.FirstBound.AvgSandwich
import PairedD1.FirstBound.Average
import PairedD1.FirstBound.Reveal
import PairedD1.FirstBound.StepRight
import PairedD1.FirstBound.StepLeft
import PairedD1.FirstBound.VarRight
import PairedD1.FirstBound.VarLeft
import PairedD1.FirstBound.VarSmall
import PairedD1.FirstBound.NoRecord
import PairedD1.FirstBound.BackArrow
import PairedD1.FirstBound.Count
import PairedD1.Balanced.ShiftId
import PairedD1.Balanced.ShiftLaw
import PairedD1.Balanced.ShiftTail
import PairedD1.Balanced.WalkAll
import PairedD1.Balanced.ChangeOrigins
import PairedD1.Balanced.PhaseChange
import PairedD1.Balanced.NeedReturn
import PairedD1.Balanced.ZeroExit
import PairedD1.Balanced.CritTail
import PairedD1.Balanced.TailMoment
import PairedD1.Balanced.CritOne
import PairedD1.Balanced.ErrBound
import PairedD1.Balanced.NormAttain
import PairedD1.Balanced.RecordAnalysis
import PairedD1.Balanced.RecordsExist
import PairedD1.Balanced.RecordsScaleHyp
import PairedD1.Balanced.RecordsRate
import PairedD1.Balanced.Move
import PairedD1.Balanced.AnchorGrid
import PairedD1.Balanced.Step
import PairedD1.Balanced.SmallOrigin
import PairedD1.Balanced.BoxBound
import PairedD1.Balanced.LinearGlue
import PairedD1.Balanced.CutLoc
import PairedD1.Balanced.PieceSup
import PairedD1.Balanced.PieceIndep
import PairedD1.Balanced.Moment
import PairedD1.Balanced.EndSign
import PairedD1.Balanced.Gap
import PairedD1.Balanced.Shoot
import PairedD1.Balanced.ZeroCount
import PairedD1.Tails.CritTwo
import PairedD1.Maps.Measurability
import PairedD1.Maps.OfLimitFamily
import PairedD1.Maps.Determinacy
import PairedD1.Maps.Union
import PairedD1.Maps.ProductLaw
import PairedD1.Paths.ResponseUnit
import PairedD1.Paths.Base
import PairedD1.Paths.Tail
import PairedD1.Paths.CutValues
import PairedD1.Paths.Dyadic
import PairedD1.Paths.RatPaths
import PairedD1.Paths.PathExtend
import PairedD1.Paths.GlueUp
import PairedD1.Paths.Macro
import PairedD1.Paths.Micro
import PairedD1.Paths.Bisect
import PairedD1.Paths.LimitCoupling
import PairedD1.Paths.High
import PairedD1.Paths.Loss
import PairedD1.Paths.Net
import PairedD1.Paths.Positive
import PairedD1.Paths.Reflect
import PairedD1.Gaps.GapLaw
import PairedD1.Gaps.Phase
import PairedD1.Gaps.OneSite
import PairedD1.Gaps.Sites
import PairedD1.Gaps.Sep
import PairedD1.Lengths.Dsize
import PairedD1.Lengths.UnitFun
import PairedD1.Lengths.NewScales
import PairedD1.Lengths.SameLaw
import PairedD1.Lengths.Upgrade
import PairedD1.Lengths.RescaleLimit
import PairedD1.Lengths.Nonzero
import PairedD1.Lengths.Split
import PairedD1.Lengths.Descent
import PairedD1.Lengths.Freq
import PairedD1.Lengths.Pulses
import PairedD1.RunningMaxima.Reflect
import PairedD1.RunningMaxima.Up
import PairedD1.RunningMaxima.Tiny
import PairedD1.RunningMaxima.Many
import PairedD1.RunningMaxima.Steps
import PairedD1.RunningMaxima.AlongNodes
import PairedD1.RunningMaxima.AlongClose
import PairedD1.RunningMaxima.TailCond
import PairedD1.RunningMaxima.Jset
import PairedD1.RunningMaxima.Outer
import PairedD1.RunningMaxima.Success
import PairedD1.RunningMaxima.Upper
import PairedD1.RunningMaxima.Lower
import PairedD1.RunningMaxima.CountRep
import PairedD1.RunningMaxima.CountTrial
import PairedD1.RunningMaxima.End
import PairedD1.RunningMaxima.Analytic
import PairedD1.RunningMaxima.TransferIncrease
import PairedD1.RunningMaxima.TransferRecords
import PairedD1.RunningMaxima.Cross
import PairedD1.Variance.Steps
import PairedD1.Variance.LawsFields
import PairedD1.Variance.LawPaths
import PairedD1.Variance.StripCorner
import PairedD1.Variance.StripSquare
import PairedD1.Gaps.StripCouple
import PairedD1.Variance.StripLimit
import PairedD1.Variance.Orient
import PairedD1.Variance.Sum
import PairedD1.Variance.Rough
import PairedD1.Variance.MaxWindow
import PairedD1.Variance.MaxFormula
import PairedD1.Variance.AgreeWeight
import PairedD1.Variance.AgreeClose
import PairedD1.Variance.Small
import PairedD1.Tails.Poly

open MeasureTheory ArwStacks ArwHyper ArwPoint

namespace ArwPaired

/-- The sandpile centred at the Poisson threshold. -/
local notation "𝓟" => pileModels (rhoCS 1 : ℝ)

theorem rootPileClosed
    (partB : ∃ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates 1 (fun _ => parityBits) ρ) :
    PileChain ∧ DensTheorem ∧ FullTheorem ∧ PolyTheorem :=
  rootPile
    (pA := partA_closed) (partB := partB) (partC := partC_closed) (densOfB := DensOfB_holds)
    (eBridge := LineBridge_holds) (eTail := TailWindow_holds) (eCount := CountFromBound_holds)
    (eLimit := CentreLimit_holds) (eDouble := Doubling_holds) (eDyadic := DyadicSum_holds)
    (eEnds := EndsFromCentred_holds) (h1a := L1a_holds 𝓟) (h1b := L1b_holds 𝓟) (h2a := L2a_holds 𝓟)
    (h2b := L2b_holds 𝓟) (h2c := L2c_holds 𝓟) (h3 := L3_holds 𝓟) (h4a := L4a_holds 𝓟)
    (h4b := L4b_holds 𝓟) (h4c := L4c_holds 𝓟) (h5a := L5a_holds 𝓟) (h5a2 := L5a2_holds 𝓟)
    (h5b := L5b_holds) (h6a := L6a_holds) (h6b := L6b_holds 𝓟) (h6b2 := L6b2_holds 𝓟)
    (h6c := L6c_holds 𝓟) (h6d := L6d_holds 𝓟) (h7a := L7a_holds 𝓟) (h7b := L7b_holds 𝓟)
    (h8a := AnyPhaseStmt_holds 𝓟) (h8b1 := L8b1_holds 𝓟) (h8b2 := L8b2_holds 𝓟)
    (h8c := ShiftSpaceStmt_holds 𝓟) (h9a := L9a_holds) (h9b := L9b_holds 𝓟) (h9c := L9c_holds 𝓟)
    (h9d := L9d_holds 𝓟) (h10a1 := L10a1_holds) (h10a2 := L10a2_holds 𝓟) (h10b0 := L10b0_holds 𝓟)
    (h10b := L10b_holds 𝓟) (h10c1a := L10c1a_holds 𝓟) (h10c1b := L10c1b_holds 𝓟)
    (h10c2 := L10c2_holds 𝓟) (h10c3 := L10c3_holds 𝓟) (h11a := L11a_holds 𝓟) (h11b := L11b_holds 𝓟)
    (h11c := L11c_holds 𝓟) (pSolAE := P1_SolAE_holds 𝓟) (pPinned := P1_Pinned_holds 𝓟)
    (pMeas := P1_Meas_holds) (pMono := P1_Mono_holds 𝓟) (pRestr := P1_Restriction_holds 𝓟)
    (pGlue := P1_Glue_holds 𝓟) (pTrans := P1_Translate_holds 𝓟) (pZero := P1_Zero_holds 𝓟)
    (pTreeProb := P1_TreeProb_holds 𝓟) (pSelected := P1_TreeSelected_holds 𝓟)
    (pSampler := P1_Sampler_holds 𝓟) (pJoint := P1_ZeroJoint_holds 𝓟)
    (pWalkMaps := P1_WalkMaps_holds 𝓟) (pWalkChange := P1_WalkChange_holds 𝓟)
    (pMGF := P1_WalkMGF_holds 𝓟) (pHoeff := P1_Hoeffding_holds 𝓟) (pBern := P1_Bernstein_holds 𝓟)
    (pCoarseTree := P1_CoarseTree_holds 𝓟) (pCoarseLeft := P1_CoarseLeft_holds 𝓟)
    (pCoarse := P1_Coarse_holds 𝓟) (pSource := P1_SourceChange_holds 𝓟)
    (pOneSide := P1_OneSide_holds) (pMove := P1_MoveBox_holds 𝓟) (pSmall := P1_SmallLengths_holds 𝓟)
    (pAnchors := P1_Anchors_holds 𝓟) (pDet := P1_DetStep_holds) (pStep := P1_OriginStep_holds 𝓟)
    (pUniform := P1_Uniform_holds 𝓟) (pRecords := P1_Records_holds 𝓟)
    (pLoc := P1_BoxesLocated_holds 𝓟) (pSup := P1_BoxesSup_holds 𝓟) (pLinear := P1_Linear_holds)
    (pStrong := P1_Strong_holds 𝓟) (pSand := P1_AvgSandwich_holds 𝓟)
    (pAverage := P1_Average_holds 𝓟) (pReveal := P1_Reveal_holds) (pRight := P1_StepRight_holds)
    (pLeft := P1_StepLeft_holds) (pVarR := P1_VarRight_holds 𝓟) (pVarL := P1_VarLeft_holds 𝓟)
    (pVarS := P1_VarSmall_holds 𝓟) (pNoRec := P1_NoRecord_holds 𝓟) (pBack := P1_BackArrow_holds 𝓟)
    (pCount := P1_Count_holds 𝓟) (shiftId := ShiftId_holds) (shiftLaw := ShiftLaw_holds 𝓟)
    (shiftTail := ShiftTail_holds 𝓟) (walkAll := WalkAllStmt_holds 𝓟)
    (origins := ChangeOriginsStmt_holds 𝓟) (phase := PhaseChangeStmt_holds 𝓟)
    (needRet := NeedReturnStmt_holds 𝓟) (zeroExit := ZeroExitStmt_holds 𝓟)
    (critTail := CritTailStmt_holds 𝓟) (tailMoment := TailMomentStmt_holds)
    (critOne := CritOneStmt_holds 𝓟) (errBound := ErrBoundStmt_holds 𝓟)
    (normAttain := NormAttainStmt_holds 𝓟) (recordAn := RecordAnalysisStmt_holds)
    (records := RecordsExistStmt_holds 𝓟) (recordsHyp := RecordsScaleHypStmt_holds 𝓟)
    (recordsRate := RecordsRateStmt_holds 𝓟) (move := MoveStmt_holds 𝓟)
    (anchors := AnchorGridStmt_holds 𝓟) (step := StepStmt_holds 𝓟)
    (small := SmallOriginStmt_holds 𝓟) (box := BoxBoundStmt_holds 𝓟)
    (glue := LinearGlueStmt_holds 𝓟) (cutLoc := CutLocStmt_holds 𝓟)
    (pieceSup := PieceSupStmt_holds 𝓟) (indep := PieceIndepStmt_holds 𝓟)
    (moment := MomentStmt_holds 𝓟) (endSign := EndSignStmt_holds 𝓟) (gap := GapStmt_holds 𝓟)
    (shoot := ShootStmt_holds 𝓟) (zeroCount := ZeroCountStmt_holds 𝓟)
    (critTwo := CritTwoRowStmt_holds 𝓟) (a1 := Maps.A1_holds) (a2 := Maps.A2_holds)
    (a3 := Maps.A3_holds) (a4 := Maps.A4_holds) (a5 := Maps.A5_holds) (qs := Paths.QStmt_holds 𝓟)
    (base := Paths.BasePiece_holds 𝓟) (tail := Paths.TailPiece_holds)
    (cutValues := Paths.CutValuesStmt_holds 𝓟) (dyadic := Paths.DyadicStmt_holds)
    (ratPaths := Paths.RatPathsPiece_holds) (extend := Paths.PathExtendPiece_holds)
    (glueUp := Paths.GlueUpPiece_holds 𝓟) (macro_ := Paths.MacroPiece_holds 𝓟)
    (micro := Paths.MicroPiece_holds 𝓟) (bisect := Paths.BisectPiece_holds 𝓟)
    (limit := Paths.LimitCouplingPiece_holds 𝓟) (high := Paths.HighStmt_holds)
    (loss := Paths.LossStmt_holds) (net := Paths.NetStmt_holds) (positive := Paths.PositivePiece_holds)
    (refl := Paths.ReflectStmt_holds) (gapLaw := GapLawPiece_holds) (gapPhase := PhasePiece_holds)
    (oneSiteG := OneSitePiece_holds) (sites := SitesPiece_holds) (sep := SepPiece_holds 𝓟)
    (dsize := Lengths.DsizePiece_holds 𝓟) (unitFun := Lengths.UnitFunStmt_holds)
    (newScales := Lengths.NewScalesPiece_holds 𝓟) (sameLaw := Lengths.SameLawPiece_holds)
    (upgrade := Lengths.UpgradePiece_holds 𝓟) (rescaleLim := Lengths.RescaleLimitPiece_holds 𝓟)
    (nonzero := Lengths.NonzeroPiece_holds 𝓟) (split := Lengths.SplitPiece_holds 𝓟)
    (descent := Lengths.DescentPiece_holds 𝓟) (freq := Lengths.FreqStmt_holds)
    (pulses := Lengths.PulsesPiece_holds 𝓟) (rReflect := RunningMaxima.ReflectPiece_holds)
    (rUp := RunningMaxima.UpPiece_holds) (rTiny := RunningMaxima.TinyPiece_holds) (rMany := RunningMaxima.ManyPiece_holds)
    (rAlong := RunningMaxima.alongPiece_of_halves RunningMaxima.AlongNodesPiece_holds RunningMaxima.AlongClosePiece_holds)
    (rTailCond := RunningMaxima.TailCondPiece_holds) (rJset := RunningMaxima.JsetPiece_holds)
    (rOuter := RunningMaxima.OuterPiece_holds) (rSuccess := RunningMaxima.SuccessPiece_holds)
    (rUpper := RunningMaxima.UpperPiece_holds) (rLower := RunningMaxima.LowerPiece_holds)
    (rCount := RunningMaxima.countPiece_of_halves RunningMaxima.CountRepPiece_holds RunningMaxima.CountTrialPiece_holds)
    (rEnd := RunningMaxima.EndPiece_holds) (rAnalytic := RunningMaxima.AnalyticPiece_holds)
    (rIncrease := RunningMaxima.TransferIncreasePiece_holds) (rRecords := RunningMaxima.TransferRecordsPiece_holds)
    (rCross := RunningMaxima.CrossPiece_holds)
    (hLaws := Variance.lawsPiece_of_parts Variance.LawsFieldsPiece_holds Variance.LawPathsPiece_holds)
    (hCorner := Variance.StripCornerPiece_holds 𝓟) (hSquare := Variance.StripSquarePiece_holds 𝓟)
    (hCouple := StripCouplePiece_holds 𝓟) (hLimit := Variance.StripLimitPiece_holds 𝓟)
    (hOrient := Variance.OrientPiece_holds 𝓟) (hSum := Variance.SumPiece_holds)
    (hRough := Variance.RoughPiece_holds)
    (hMax := Variance.maxPiece_of_parts Variance.MaxWindowPiece_holds Variance.MaxFormulaPiece_holds)
    (hAgree := Variance.agreePiece_of_parts Variance.AgreeWeightPiece_holds Variance.AgreeClosePiece_holds)
    (hSmall := Variance.SmallPiece_holds) (poly := PolyPiece_holds)

end ArwPaired

#print axioms ArwPaired.rootPileClosed
