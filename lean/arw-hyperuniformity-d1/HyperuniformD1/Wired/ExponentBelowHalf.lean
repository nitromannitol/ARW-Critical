import HyperuniformD1.Assembly
import HyperuniformD1.Wired.Statements

/-!
Five statements used for the wired limit: the bound at some exponent below one half, the count at
zero source, the return comparison, the first bound on the line and the second part of the critical
theorem. The proofs follow those of `hyperuniform_open`, stopped before its last step.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-- The bound cannot fail at every exponent below one half. -/
theorem smallBound_of
    -- the limiting family and its inputs: `LeastOnLine` and the four from balanced inputs
    (hL : LimitRoot) (hLeast : LeastOnLine) (hBox : BoxBound) (hUnif : UniformMoment)
    (hChange : ChangeOrigins) (hPhase : PhaseChange)
    -- balanced inputs
    (hExist : RecordsExist) (hScale : RecordsScaleHyp)
    (hShiftLaw : ShiftLaw) (hShiftTail : ShiftTail) (hRate : RecordsRate)
    -- paths
    (hFam : NeedFamily) (hReflect : Paths.ReflectStmt)
    (hLocal : Paths.LocalStmt) (hGap : Paths.GapCoupling) (hLimit : Paths.LimitCoupling)
    -- the changes of origin, and restriction to a part
    (hShiftId : ShiftId) (hGood : GoodAE) (hRestriction : Restriction)
    -- the maps of intervals
    (hBelow : BelowStmt) (hEv : EvMeasurableStmt) (hGlueM : GlueMeasurableStmt)
    (hData : DataStmt) (hGlue : GlueStmt) (hPieces : PiecesLawStmt) (hGlueLaw : GlueLawStmt)
    -- lengths and running maxima
    (hNear : ForBoth NeedNearIncrease)
    -- running maxima
    (hRecords : ForBoth NeedRecords)
    -- the statements of the variance reduction
    (hLaws : LawsPiece) (hStrip : StripPiece) (hOrient : OrientPiece) (hSum : SumPiece)
    (hRough : RoughPiece) (hMax : MaxPiece) (hAgree : AgreePiece) (hSmall : SmallPiece) :
    Wired.SmallBound := by
  have strip : ForBoth Strip :=
    hStrip hEv hData hReflect hShiftId hGood hRestriction hLocal hGap hLimit hShiftLaw hShiftTail
        hScale hRate hFam
  have laws := hLaws hBelow hEv hGlueM hData hGlue hPieces hGlueLaw
  intro lam hlam
  by_cases hb : ∃ β : ℝ, β < 1 / 2 ∧ HasBound lam β
  · exact hb
  · exfalso
    obtain ⟨ε, S, hS⟩ := hExist lam hlam fun β hβ h => hb ⟨β, hβ, h⟩
    obtain ⟨φ, hφ, Ω, _, P, _, F, G, R, hF⟩ :=
      hL hLeast hBox hUnif hChange hPhase lam _ _ _ _ S (hScale lam ε S hS)
    have get : ∀ {X : (Ω : Type) → [MeasurableSpace Ω] → Measure Ω →
          (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → Prop},
        ForRecords X → X Ω P F G :=
      fun h => h lam ε S hS φ hφ Ω P F G R hF
    have fam : FullFamily P F G Real.sqrt 1 := get hFam
    have famR := hReflect Ω P F G _ _ fam
    have zero : ∀ μ : ℚ → Measure MapData, Laws μ → LawPaths μ → NeedNearIncrease μ →
        NeedRecords μ → Strip μ →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → evariance (Yof δ) (μ T) = 0 := by
      intro μ l p n r s δ hδ hδ1 T hT
      have hmax := hMax hEv hGlueM μ l p n
      have hagree := hAgree hEv hGlueM μ l p r hmax
      exact evariance_Yof_eq_zero (hSum hEv hGlueM μ l p) (hRough hBelow hEv hGlueM μ l p)
        (hSmall hEv hGlueM μ l p s hmax hagree) hδ hδ1 hT
    obtain ⟨T, hT, δ, hδ, hδ1, hpos⟩ := get (hOrient hEv hData hReflect hFam)
    obtain ⟨l, p⟩ := laws Ω P F G fam
    obtain ⟨l', p'⟩ := laws Ω P _ _ famR
    rcases hpos with h | h
    · exact h (zero _ l p (get hNear).1 (get hRecords).1 (get strip).1 δ hδ hδ1 T hT)
    · exact h (zero _ l' p' (get hNear).2 (get hRecords).2 (get strip).2 δ hδ hδ1 T hT)

end ArwHyper.Variance

namespace ArwHyper

theorem small_all
    -- the limiting family
    (h1a : L1a) (h1b : L1b) (h2a : L2a) (h2b : L2b) (h2c : L2c) (h3 : L3) (h4a : L4a) (h4b : L4b)
    (h4c : L4c) (h5a : L5a) (h5a2 : L5a2) (h5b : L5b) (h6a : L6a) (h6b : L6b) (h6b2 : L6b2)
    (h6c : L6c) (h6d : L6d) (h7a : L7a) (h7b : L7b) (h8a : L8a) (h8b1 : L8b1) (h8b2 : L8b2)
    (h8c : L8c) (h9a : L9a) (h9b : L9b) (h9c : L9c) (h9d : L9d) (h10a1 : L10a1) (h10a2 : L10a2)
    (h10b0 : L10b0) (h10b : L10b) (h10c1a : L10c1a) (h10c1b : L10c1b) (h10c2 : L10c2)
    (h10c3 : L10c3) (h11a : L11a) (h11b : L11b) (h11c : L11c)
    -- the first bound
    (pSolAE : P1_SolAE) (pPinned : P1_Pinned) (pMeas : P1_Meas) (pMono : P1_Mono)
    (pRestr : P1_Restriction) (pGlue : P1_Glue) (pTrans : P1_Translate) (pZero : P1_Zero)
    (pTreeProb : P1_TreeProb) (pSelected : P1_TreeSelected) (pSampler : P1_Sampler)
    (pJoint : P1_ZeroJoint) (pWalkMaps : P1_WalkMaps) (pWalkChange : P1_WalkChange)
    (pMGF : P1_WalkMGF) (pHoeff : P1_Hoeffding) (pBern : P1_Bernstein)
    (pCoarseTree : P1_CoarseTree) (pCoarseLeft : P1_CoarseLeft) (pCoarse : P1_Coarse)
    (pSource : P1_SourceChange) (pOneSide : P1_OneSide) (pMove : P1_MoveBox)
    (pSmall : P1_SmallLengths) (pAnchors : P1_Anchors) (pDet : P1_DetStep) (pStep : P1_OriginStep)
    (pUniform : P1_Uniform) (pRecords : P1_Records) (pLoc : P1_BoxesLocated) (pSup : P1_BoxesSup)
    (pLinear : P1_Linear) (pStrong : P1_Strong) (pSand : P1_AvgSandwich) (pAverage : P1_Average)
    (pReveal : P1_Reveal) (pRight : P1_StepRight) (pLeft : P1_StepLeft) (pVarR : P1_VarRight)
    (pVarL : P1_VarLeft) (pVarS : P1_VarSmall) (pNoRec : P1_NoRecord) (pBack : P1_BackArrow)
    (pEmpty : P1_EmptyHalf) (pCount : P1_Count) (pProd : P1_Product) (pRLim : P1_RestrictLimit)
    (pRFin : P1_RestrictFinite) (pDens : P1_Density) (pFirst : P1_FirstBound)
    -- balanced inputs and the shift of the two stacks
    (shiftId : ShiftId) (shiftLaw : ShiftLaw) (shiftTail : ShiftTail) (walkAll : WalkAllStmt)
    (origins : ChangeOriginsStmt) (phase : PhaseChangeStmt) (needCount : NeedCountStmt)
    (needRestr : NeedRestrictionStmt) (needRet : NeedReturnStmt) (zeroExit : ZeroExitStmt)
    (critTail : CritTailStmt) (tailMoment : TailMomentStmt) (critOne : CritOneStmt)
    (errBound : ErrBoundStmt) (normAttain : NormAttainStmt) (recordAn : RecordAnalysisStmt)
    (records : RecordsExistStmt) (recordsHyp : RecordsScaleHypStmt) (recordsRate : RecordsRateStmt)
    (move : MoveStmt) (anchors : AnchorGridStmt) (step : StepStmt) (small : SmallOriginStmt)
    (box : BoxBoundStmt) (glue : LinearGlueStmt) (cutLoc : CutLocStmt) (pieceSup : PieceSupStmt)
    (indep : PieceIndepStmt) (moment : MomentStmt) (endSign : EndSignStmt) (gap : GapStmt)
    (shoot : ShootStmt) (zeroCount : ZeroCountStmt) (critTwo : CritTwoStmt)
    -- the maps of intervals
    (a1 : Maps.A1) (a2 : Maps.A2) (a3 : Maps.A3) (a4 : Maps.A4) (a5 : Maps.A5)
    -- paths
    (gapC : Paths.GapCouplingPiece) (qs : Paths.QStmt) (base : Paths.BasePiece)
    (tail : Paths.TailPiece) (cutValues : Paths.CutValuesStmt) (dyadic : Paths.DyadicStmt)
    (ratPaths : Paths.RatPathsPiece) (extend : Paths.PathExtendPiece) (glueUp : Paths.GlueUpPiece)
    (macro_ : Paths.MacroPiece) (micro : Paths.MicroPiece) (bisect : Paths.BisectPiece)
    (limit : Paths.LimitCouplingPiece) (sep : Paths.SepPiece) (high : Paths.HighStmt)
    (loss : Paths.LossStmt) (net : Paths.NetStmt) (positive : Paths.PositivePiece)
    (refl : Paths.ReflectStmt)
    -- lengths
    (dsize : Lengths.DsizePiece) (unitFun : Lengths.UnitFunStmt)
        (newScales : Lengths.NewScalesPiece)
    (sameLaw : Lengths.SameLawPiece) (upgrade : Lengths.UpgradePiece)
    (rescaleLim : Lengths.RescaleLimitPiece) (nonzero : Lengths.NonzeroPiece)
        (split : Lengths.SplitPiece)
    (descent : Lengths.DescentPiece) (freq : Lengths.FreqStmt) (pulses : Lengths.PulsesPiece)
    -- running maxima
    (rReflect : RunningMaxima.ReflectPiece) (rUp : RunningMaxima.UpPiece)
        (rTiny : RunningMaxima.TinyPiece)
    (rMany : RunningMaxima.ManyPiece) (rAlong : RunningMaxima.AlongPiece)
        (rTailCond : RunningMaxima.TailCondPiece)
    (rJset : RunningMaxima.JsetPiece) (rOuter : RunningMaxima.OuterPiece)
        (rSuccess : RunningMaxima.SuccessPiece)
    (rUpper : RunningMaxima.UpperPiece) (rLower : RunningMaxima.LowerPiece)
        (rCount : RunningMaxima.CountPiece)
    (rEnd : RunningMaxima.EndPiece) (rAnalytic : RunningMaxima.AnalyticPiece)
    (rIncrease : RunningMaxima.TransferIncreasePiece) (rRecords :
        RunningMaxima.TransferRecordsPiece)
    (rCross : RunningMaxima.CrossPiece)
    -- variance reduction
    (hLaws : Variance.LawsPiece) (hStrip : Variance.StripPiece) (hOrient : Variance.OrientPiece)
    (hSum : Variance.SumPiece) (hRough : Variance.RoughPiece) (hMax : Variance.MaxPiece)
    (hAgree : Variance.AgreePiece) (hSmall : Variance.SmallPiece) :
    Wired.SmallBound ∧ ZeroCount ∧ NeedReturn ∧ FirstBoundLine ∧ CritTwo := by
  -- the limiting family, the statements on the line
  have d_LineSolveStmt : LineSolveStmt := h1a leastOnLine_shared
  have d_LineShiftStmt : LineShiftStmt := h1b leastOnLine_shared
  have d_LineCutStmt : LineCutStmt := h2a leastOnLine_shared d_LineSolveStmt
  have d_OneSidedStmt : OneSidedStmt := h2b d_LineSolveStmt d_LineCutStmt
  -- the first bound and balanced inputs
  obtain ⟨⟨d_GoodAE, d_MeasOut, d_MonoInputs, d_Restriction, d_GlueLe, _, d_ZeroBound⟩,
      ⟨d_TreeProb, _, d_SamplerPi, d_ZeroJoint, d_WalkPreserve, d_WalkAdd, d_WalkChange, _,
        d_WalkBernstein⟩,
      ⟨_, _, _, d_NeedZeroBound, d_NeedSourceChange, d_NeedCoarse⟩,
      ⟨_, _, _, d_GlueLinear, _, _, _, _, d_VarBound, _⟩,
      ⟨d_ReturnIneq, _, _, d_RestrictLimit, _, _, d_FirstBoundLine⟩⟩ :=
    firstBound_assembly leastOnLine_shared shiftId shiftLaw shiftTail pSolAE pPinned pMeas pMono
        pRestr
      pGlue pTrans pZero pTreeProb pSelected pSampler pJoint pWalkMaps pWalkChange pMGF pHoeff
      pBern pCoarseTree pCoarseLeft pCoarse pSource pOneSide pMove pSmall pAnchors pDet pStep
      pUniform pRecords pLoc pSup pLinear pStrong pSand pAverage pReveal pRight pLeft pVarR pVarL
      pVarS pNoRec pBack pEmpty pCount pProd pRLim pRFin pDens pFirst
  obtain ⟨d_WalkStmt, d_ChangeOrigins, d_PhaseChange, _, d_CritTwo, d_BoxBound, d_UniformMoment,
      d_RecordsExist, d_RecordsScaleHyp, d_RecordsRate⟩ :=
    balanced_assembly d_GoodAE d_SamplerPi d_FirstBoundLine d_RestrictLimit d_ZeroBound d_ReturnIneq
      d_GlueLinear d_Restriction d_ZeroJoint d_TreeProb d_NeedSourceChange d_NeedZeroBound
      d_NeedCoarse d_LineSolveStmt d_LineShiftStmt d_LineCutStmt d_OneSidedStmt shiftId shiftLaw
      shiftTail walkAll origins phase needCount needRestr needRet zeroExit critTail tailMoment
      critOne errBound normAttain recordAn records recordsHyp recordsRate move anchors step small
      box glue cutLoc pieceSup indep moment endSign gap shoot zeroCount critTwo
  have d_ZeroExit : ZeroExit := zeroExit d_SamplerPi d_ZeroJoint (needCount d_FirstBoundLine)
  -- the limiting family, the rest
  have d_IncreaseStmt : IncreaseStmt := h3 d_BoxBound d_LineSolveStmt d_LineShiftStmt
      d_LineCutStmt d_OneSidedStmt
  have d_AnchorStmt : AnchorStmt := h4a d_ChangeOrigins
  have d_AnchorGapStmt : AnchorGapStmt := h4b d_BoxBound d_UniformMoment d_LineSolveStmt
      d_LineShiftStmt d_IncreaseStmt d_AnchorStmt
  have d_OscStmt : OscStmt := h4c d_IncreaseStmt d_AnchorGapStmt
  have d_StretchStmt : StretchStmt := h8b2 d_BoxBound d_LineSolveStmt d_LineShiftStmt
      d_LineCutStmt (h8b1 d_BoxBound d_LineSolveStmt d_LineShiftStmt d_LineCutStmt) d_OscStmt
  have d_LimitRoot : LimitRoot :=
    limitRoot_of h1a h1b h2a h2b h2c h3 h4a h4b h4c h5a h5a2 h5b
      h6a h6b h6b2 h6c h6d h7a h7b h8a h8b1 h8b2 h8c h9a h9b h9c h9d h10a1 h10a2 h10b0 h10b h10c1a
      h10c1b h10c2 h10c3 h11a h11b h11c
  have d_LimitFamily : LimitFamily :=
    d_LimitRoot leastOnLine_shared d_BoxBound d_UniformMoment d_ChangeOrigins d_PhaseChange
  -- the maps of intervals
  obtain ⟨d_EvMeasurable, d_MapFamily, d_Data, d_Glue, d_PiecesLaw, d_GlueLaw⟩ :=
    Maps.mapsRoot_of a1 a2 a3 a4 a5
  -- paths
  obtain ⟨d_NeedFamily, d_FamilyStmt, d_PathsStmt, d_LocalStmt, d_Reflect, d_High, d_Positive⟩ :=
    Paths.paths_assembly d_MapFamily d_Data d_LineShiftStmt d_OscStmt d_GoodAE d_MeasOut
        d_Restriction
      d_MonoInputs d_GlueLe d_TreeProb d_WalkPreserve d_WalkAdd d_WalkChange d_WalkBernstein
      d_NeedSourceChange shiftId shiftLaw shiftTail d_ZeroExit d_BoxBound d_ChangeOrigins
      d_RecordsScaleHyp d_RecordsRate qs base tail cutValues dyadic ratPaths extend glueUp macro_
      micro bisect gapC limit sep high loss net positive refl
  have d_LimitCoupling : Paths.LimitCoupling := limit d_OscStmt d_MapFamily d_Data
  -- lengths and running maxima
  have d_NeedUnits : RunningMaxima.NeedUnits :=
    Lengths.lengths_assembly d_LimitFamily d_MapFamily d_Data d_LineShiftStmt d_OscStmt
        d_IncreaseStmt
      d_StretchStmt d_GoodAE d_MonoInputs d_Restriction d_VarBound d_BoxBound d_UniformMoment
      d_RecordsScaleHyp d_RecordsRate d_FamilyStmt d_PathsStmt d_Positive dsize unitFun newScales
      sameLaw upgrade rescaleLim nonzero split descent freq pulses
  have d_Main : RunningMaxima.MainStmt :=
    RunningMaxima.assembly d_NeedUnits d_Reflect d_High rReflect rUp rTiny rMany rAlong rTailCond
        rJset rOuter
      rSuccess rUpper rLower rCount rEnd rAnalytic rIncrease rRecords d_EvMeasurable d_Data rCross
  -- variance reduction
  have d_SmallBound : Wired.SmallBound := Variance.smallBound_of d_LimitRoot leastOnLine_shared
      d_BoxBound d_UniformMoment
      d_ChangeOrigins d_PhaseChange d_RecordsExist d_RecordsScaleHyp shiftLaw shiftTail
      d_RecordsRate d_NeedFamily d_Reflect d_LocalStmt gapC d_LimitCoupling shiftId d_GoodAE
      d_Restriction a1.1 d_EvMeasurable a1.2.2 d_Data d_Glue d_PiecesLaw d_GlueLaw d_Main.1
      d_Main.2 hLaws hStrip hOrient hSum hRough hMax hAgree hSmall
  exact ⟨d_SmallBound,
    zeroCount d_WalkStmt shiftLaw (shoot d_GoodAE endSign gap shiftTail) d_BoxBound
      d_LineShiftStmt,
    needRet d_GoodAE d_ZeroBound d_ReturnIneq, d_FirstBoundLine, d_CritTwo⟩

end ArwHyper
