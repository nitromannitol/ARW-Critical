/-
`PileChain`, `DensTheorem` (`t:dens`), `FullTheorem` (`th:full`) and `PolyTheorem` (`co:poly`) from
the single statements. The sections common with activated random walk are applied to one another
with `𝓜 = pileModels (rhoCS 1)`.
-/
import PairedD1.Pile.Statements
import PairedD1.Gaps.Statements
import PairedD1.Tails.Statements
import PairedD1.Tails.EndStatements
import PairedD1.LimitFamily.All
import PairedD1.Maps.All
import PairedD1.FirstBound.All
import PairedD1.Balanced.All
import PairedD1.Paths.All
import PairedD1.Lengths.All
import PairedD1.RunningMaxima.All
import PairedD1.Variance.All
import PairedD1.Common.LeastOnLine

open MeasureTheory ArwStacks ArwHyper ArwPoint

namespace ArwPaired

/-- The sandpile centred at the Poisson threshold. -/
local notation "𝓟" => pileModels (rhoCS 1 : ℝ)

theorem rootPile
    (pA : PartA)
    (partB : ∃ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates 1 (fun _ => parityBits) ρ)
    (partC : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates 1 (fun _ => parityBits) ρ → ρ = rhoCS 1)
    -- t:dens for the chain, from the concentration on the graph `[1, n]`
    (densOfB : PileLaw → Concentrates 1 (fun _ => parityBits) (rhoCS 1 : ℝ) → DensTheorem)
    (eBridge : LineBridge) (eTail : TailWindow) (eCount : CountFromBound) (eLimit : CentreLimit)
    (eDouble : Doubling) (eDyadic : DyadicSum) (eEnds : EndsFromCentred)
    (h1a : L1a 𝓟) (h1b : L1b 𝓟) (h2a : L2a 𝓟) (h2b : L2b 𝓟) (h2c : L2c 𝓟) (h3 : L3 𝓟) (h4a : L4a 𝓟)
    (h4b : L4b 𝓟)
    (h4c : L4c 𝓟) (h5a : L5a 𝓟) (h5a2 : L5a2 𝓟) (h5b : L5b) (h6a : L6a) (h6b : L6b 𝓟)
    (h6b2 : L6b2 𝓟)
    (h6c : L6c 𝓟) (h6d : L6d 𝓟) (h7a : L7a 𝓟) (h7b : L7b 𝓟) (h8a : L8a 𝓟) (h8b1 : L8b1 𝓟)
    (h8b2 : L8b2 𝓟)
    (h8c : L8c 𝓟) (h9a : L9a) (h9b : L9b 𝓟) (h9c : L9c 𝓟) (h9d : L9d 𝓟) (h10a1 : L10a1)
    (h10a2 : L10a2 𝓟)
    (h10b0 : L10b0 𝓟) (h10b : L10b 𝓟) (h10c1a : L10c1a 𝓟) (h10c1b : L10c1b 𝓟) (h10c2 : L10c2 𝓟)
    (h10c3 : L10c3 𝓟) (h11a : L11a 𝓟) (h11b : L11b 𝓟) (h11c : L11c 𝓟)
    (pSolAE : P1_SolAE 𝓟) (pPinned : P1_Pinned 𝓟) (pMeas : P1_Meas) (pMono : P1_Mono 𝓟)
    (pRestr : P1_Restriction 𝓟) (pGlue : P1_Glue 𝓟) (pTrans : P1_Translate 𝓟) (pZero : P1_Zero 𝓟)
    (pTreeProb : P1_TreeProb 𝓟) (pSelected : P1_TreeSelected 𝓟) (pSampler : P1_Sampler 𝓟)
    (pJoint : P1_ZeroJoint 𝓟) (pWalkMaps : P1_WalkMaps 𝓟) (pWalkChange : P1_WalkChange 𝓟)
    (pMGF : P1_WalkMGF 𝓟) (pHoeff : P1_Hoeffding 𝓟) (pBern : P1_Bernstein 𝓟)
    (pCoarseTree : P1_CoarseTree 𝓟) (pCoarseLeft : P1_CoarseLeft 𝓟) (pCoarse : P1_Coarse 𝓟)
    (pSource : P1_SourceChange 𝓟) (pOneSide : P1_OneSide) (pMove : P1_MoveBox 𝓟)
    (pSmall : P1_SmallLengths 𝓟) (pAnchors : P1_Anchors 𝓟) (pDet : P1_DetStep)
    (pStep : P1_OriginStep 𝓟)
    (pUniform : P1_Uniform 𝓟) (pRecords : P1_Records 𝓟) (pLoc : P1_BoxesLocated 𝓟)
    (pSup : P1_BoxesSup 𝓟)
    (pLinear : P1_Linear) (pStrong : P1_Strong 𝓟) (pSand : P1_AvgSandwich 𝓟)
    (pAverage : P1_Average 𝓟)
    (pReveal : P1_Reveal) (pRight : P1_StepRight) (pLeft : P1_StepLeft) (pVarR : P1_VarRight 𝓟)
    (pVarL : P1_VarLeft 𝓟) (pVarS : P1_VarSmall 𝓟) (pNoRec : P1_NoRecord 𝓟) (pBack : P1_BackArrow 𝓟)
    (pCount : P1_Count 𝓟)
    (shiftId : ShiftId) (shiftLaw : ShiftLaw 𝓟) (shiftTail : ShiftTail 𝓟) (walkAll : WalkAllStmt 𝓟)
    (origins : ChangeOriginsStmt 𝓟) (phase : PhaseChangeStmt 𝓟) (needRet : NeedReturnStmt 𝓟)
    (zeroExit : ZeroExitStmt 𝓟) (critTail : CritTailStmt 𝓟) (tailMoment : TailMomentStmt)
    (critOne : CritOneStmt 𝓟) (errBound : ErrBoundStmt 𝓟) (normAttain : NormAttainStmt 𝓟)
    (recordAn : RecordAnalysisStmt) (records : RecordsExistStmt 𝓟)
    (recordsHyp : RecordsScaleHypStmt 𝓟) (recordsRate : RecordsRateStmt 𝓟) (move : MoveStmt 𝓟)
    (anchors : AnchorGridStmt 𝓟) (step : StepStmt 𝓟) (small : SmallOriginStmt 𝓟)
    (box : BoxBoundStmt 𝓟)
    (glue : LinearGlueStmt 𝓟) (cutLoc : CutLocStmt 𝓟) (pieceSup : PieceSupStmt 𝓟)
    (indep : PieceIndepStmt 𝓟) (moment : MomentStmt 𝓟) (endSign : EndSignStmt 𝓟) (gap : GapStmt 𝓟)
    (shoot : ShootStmt 𝓟) (zeroCount : ZeroCountStmt 𝓟) (critTwo : CritTwoRowStmt 𝓟)
    -- the maps of intervals
    (a1 : Maps.A1) (a2 : Maps.A2) (a3 : Maps.A3) (a4 : Maps.A4) (a5 : Maps.A5)
    (qs : Paths.QStmt 𝓟) (base : Paths.BasePiece 𝓟) (tail : Paths.TailPiece)
    (cutValues : Paths.CutValuesStmt 𝓟) (dyadic : Paths.DyadicStmt) (ratPaths : Paths.RatPathsPiece)
    (extend : Paths.PathExtendPiece) (glueUp : Paths.GlueUpPiece 𝓟) (macro_ : Paths.MacroPiece 𝓟)
    (micro : Paths.MicroPiece 𝓟) (bisect : Paths.BisectPiece 𝓟) (limit : Paths.LimitCouplingPiece 𝓟)
    (high : Paths.HighStmt) (loss : Paths.LossStmt) (net : Paths.NetStmt)
    (positive : Paths.PositivePiece) (refl : Paths.ReflectStmt)
    (gapLaw : GapLawPiece) (gapPhase : PhasePiece) (oneSiteG : OneSitePiece) (sites : SitesPiece)
    (sep : ArwPaired.SepPiece 𝓟)
    (dsize : Lengths.DsizePiece 𝓟) (unitFun : Lengths.UnitFunStmt) (newScales : Lengths.NewScalesPiece 𝓟)
    (sameLaw : Lengths.SameLawPiece) (upgrade : Lengths.UpgradePiece 𝓟)
    (rescaleLim : Lengths.RescaleLimitPiece 𝓟) (nonzero : Lengths.NonzeroPiece 𝓟)
    (split : Lengths.SplitPiece 𝓟)
    (descent : Lengths.DescentPiece 𝓟) (freq : Lengths.FreqStmt) (pulses : Lengths.PulsesPiece 𝓟)
    (rReflect : RunningMaxima.ReflectPiece) (rUp : RunningMaxima.UpPiece) (rTiny : RunningMaxima.TinyPiece)
    (rMany : RunningMaxima.ManyPiece) (rAlong : RunningMaxima.AlongPiece) (rTailCond : RunningMaxima.TailCondPiece)
    (rJset : RunningMaxima.JsetPiece) (rOuter : RunningMaxima.OuterPiece) (rSuccess : RunningMaxima.SuccessPiece)
    (rUpper : RunningMaxima.UpperPiece) (rLower : RunningMaxima.LowerPiece) (rCount : RunningMaxima.CountPiece)
    (rEnd : RunningMaxima.EndPiece) (rAnalytic : RunningMaxima.AnalyticPiece)
    (rIncrease : RunningMaxima.TransferIncreasePiece) (rRecords : RunningMaxima.TransferRecordsPiece)
    (rCross : RunningMaxima.CrossPiece)
    (hLaws : Variance.LawsPiece) (hCorner : Variance.StripCornerPiece 𝓟) (hSquare : Variance.StripSquarePiece 𝓟)
    (hCouple : ArwPaired.StripCouplePiece 𝓟) (hLimit : Variance.StripLimitPiece 𝓟)
    (hOrient : Variance.OrientPiece 𝓟) (hSum : Variance.SumPiece) (hRough : Variance.RoughPiece)
    (hMax : Variance.MaxPiece) (hAgree : Variance.AgreePiece) (hSmall : Variance.SmallPiece)
    (poly : PolyPiece) :
    PileChain ∧ DensTheorem ∧ FullTheorem ∧ PolyTheorem := by
  obtain ⟨models, _, _, chain, law, _, _, emptyHalf, _, window⟩ := pA
  -- the density
  obtain ⟨ρ, hρ, hconc⟩ := partB
  have hρeq : ρ = rhoCS 1 := partC ρ hρ hconc
  have density : (rhoCS 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := hρeq ▸ hρ
  have dens : DensTheorem := densOfB law (hρeq ▸ hconc)
  have least : LeastOnLine 𝓟 := leastOnLine_shared 𝓟
  have d_LineSolveStmt : LineSolveStmt 𝓟 := h1a least
  have d_LineShiftStmt : LineShiftStmt 𝓟 := h1b least
  have d_LineCutStmt : LineCutStmt 𝓟 := h2a least d_LineSolveStmt
  have d_OneSidedStmt : OneSidedStmt 𝓟 := h2b d_LineSolveStmt d_LineCutStmt
  obtain ⟨⟨d_GoodAE, d_MeasOut, d_MonoInputs, d_Restriction, d_GlueLe, _, d_ZeroBound⟩,
      ⟨d_TreeProb, _, d_SamplerPi, d_ZeroJoint, d_WalkPreserve, d_WalkAdd, d_WalkChange, _,
        d_WalkBernstein⟩,
      ⟨_, _, _, d_NeedZeroBound, d_NeedSourceChange, d_NeedCoarse⟩,
      ⟨_, _, _, d_GlueLinear, _, _, _, _, d_VarBound, _⟩,
      ⟨d_ReturnIneq, d_CountBound⟩⟩ :=
    row1_root least shiftId shiftLaw shiftTail pSolAE pPinned pMeas pMono pRestr
      pGlue pTrans pZero pTreeProb pSelected pSampler pJoint pWalkMaps pWalkChange pMGF pHoeff
      pBern pCoarseTree pCoarseLeft pCoarse pSource pOneSide pMove pSmall pAnchors pDet pStep
      pUniform pRecords pLoc pSup pLinear pStrong pSand pAverage pReveal pRight pLeft pVarR pVarL
      pVarS pNoRec pBack (emptyHalf _) pCount
  have d_NeedCount : NeedCount 𝓟 := (partE_of models law chain window dens d_CountBound density
    eBridge eTail eCount eLimit eDouble eDyadic eEnds).2
  obtain ⟨_, d_ChangeOrigins, d_PhaseChange, _, d_CritTwoRow, d_BoxBound, d_UniformMoment,
      d_RecordsExist, d_RecordsScaleHyp, d_RecordsRate⟩ :=
    row2_root d_GoodAE d_SamplerPi d_NeedCount d_ZeroBound d_ReturnIneq
      d_GlueLinear d_Restriction d_ZeroJoint d_TreeProb d_NeedSourceChange d_NeedZeroBound
      d_NeedCoarse d_LineSolveStmt d_LineShiftStmt d_LineCutStmt d_OneSidedStmt shiftId shiftLaw
      shiftTail walkAll origins phase needRet zeroExit critTail tailMoment
      critOne errBound normAttain recordAn records recordsHyp recordsRate move anchors step small
      box glue cutLoc pieceSup indep moment endSign gap shoot zeroCount critTwo
  have d_ZeroExit : ZeroExit 𝓟 := zeroExit d_SamplerPi d_ZeroJoint d_NeedCount
  have d_IncreaseStmt : IncreaseStmt 𝓟 := h3 d_BoxBound d_LineSolveStmt d_LineShiftStmt
      d_LineCutStmt d_OneSidedStmt
  have d_AnchorStmt : AnchorStmt 𝓟 := h4a d_ChangeOrigins
  have d_AnchorGapStmt : AnchorGapStmt 𝓟 := h4b d_BoxBound d_UniformMoment d_LineSolveStmt
      d_LineShiftStmt d_IncreaseStmt d_AnchorStmt
  have d_OscStmt : OscStmt 𝓟 := h4c d_IncreaseStmt d_AnchorGapStmt
  have d_StretchStmt : StretchStmt 𝓟 := h8b2 d_BoxBound d_LineSolveStmt d_LineShiftStmt
      d_LineCutStmt (h8b1 d_BoxBound d_LineSolveStmt d_LineShiftStmt d_LineCutStmt) d_OscStmt
  have d_LimitRoot : LimitRoot 𝓟 :=
    limitRoot_of h1a h1b h2a h2b h2c h3 h4a h4b h4c h5a h5a2 h5b
      h6a h6b h6b2 h6c h6d h7a h7b h8a h8b1 h8b2 h8c h9a h9b h9c h9d h10a1 h10a2 h10b0 h10b h10c1a
      h10c1b h10c2 h10c3 h11a h11b h11c
  have d_LimitFamily : LimitFamily 𝓟 :=
    d_LimitRoot least d_BoxBound d_UniformMoment d_ChangeOrigins d_PhaseChange
  -- the maps of intervals
  obtain ⟨d_EvMeasurable, d_MapFamily, d_Data, d_Glue, d_PiecesLaw, d_GlueLaw⟩ :=
    Maps.mapsRoot_of a1 a2 a3 a4 a5
  -- the coupling across gaps
  have d_GapCoupling : ArwPaired.GapCoupling 𝓟 :=
    PileGapCoupling_of gapLaw gapPhase oneSiteG sites _
  obtain ⟨d_NeedFamily, d_FamilyStmt, d_PathsStmt, d_LocalStmt, d_Reflect, d_High, d_Positive⟩ :=
    Paths.row3_root d_MapFamily d_Data d_LineShiftStmt d_OscStmt d_GoodAE d_MeasOut d_Restriction
      d_MonoInputs d_GlueLe d_TreeProb d_WalkPreserve d_WalkAdd d_WalkChange d_WalkBernstein
      d_NeedSourceChange shiftId shiftLaw shiftTail d_ZeroExit d_BoxBound d_ChangeOrigins
      d_RecordsScaleHyp d_RecordsRate qs base tail cutValues dyadic ratPaths extend glueUp macro_
      micro bisect d_GapCoupling limit sep high loss net positive refl
  have d_LimitCoupling : Paths.LimitCoupling 𝓟 := limit d_OscStmt d_MapFamily d_Data
  have d_NeedUnits : RunningMaxima.NeedUnits 𝓟 :=
    Lengths.row4_root d_LimitFamily d_MapFamily d_Data d_LineShiftStmt d_OscStmt d_IncreaseStmt
      d_StretchStmt d_GoodAE d_MonoInputs d_Restriction d_VarBound d_BoxBound d_UniformMoment
      d_RecordsScaleHyp d_RecordsRate d_FamilyStmt d_PathsStmt d_Positive dsize unitFun newScales
      sameLaw upgrade rescaleLim nonzero split descent freq pulses
  have d_Main : RunningMaxima.MainStmt 𝓟 :=
    RunningMaxima.row5 d_NeedUnits d_Reflect d_High rReflect rUp rTiny rMany rAlong rTailCond rJset rOuter
      rSuccess rUpper rLower rCount rEnd rAnalytic rIncrease rRecords d_EvMeasurable d_Data rCross
  have d_Strip : ArwPaired.StripPiece 𝓟 := strip_of _ hCorner hSquare hCouple hLimit
  have d_NoFailure : NoFailure 𝓟 :=
    Variance.noFailure_of d_LimitRoot least d_BoxBound d_UniformMoment d_ChangeOrigins
      d_PhaseChange d_RecordsExist d_RecordsScaleHyp shiftLaw shiftTail d_RecordsRate d_NeedFamily
      d_Reflect d_LocalStmt d_GapCoupling d_LimitCoupling shiftId d_GoodAE d_Restriction a1.1
      d_EvMeasurable a1.2.2 d_Data d_Glue d_PiecesLaw d_GlueLaw d_Main.1 d_Main.2 hLaws d_Strip
      hOrient hSum hRough hMax hAgree hSmall
  have full := partH_of models density chain law window d_NoFailure d_CritTwoRow poly
  exact ⟨chain, dens, full.1, full.2⟩

end ArwPaired

#print axioms ArwPaired.rootPile
