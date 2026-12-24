import HyperuniformD1.Balanced.Statements

/-!
The statements on balanced inputs follow from the statements they are reduced to and from what the
other parts give. Those statements are hypotheses here.
-/

namespace ArwHyper

theorem balanced_assembly
    -- statements on sampling, counts and the line with a source
    (good : GoodAE) (sampler : SamplerPi) (first : FirstBoundLine) (restrict : RestrictLimit)
    (zero : ZeroBound) (ret : ReturnIneq) (linear : GlueLinear)
    (restr : Restriction) (joint : ZeroJoint)
    -- under the tree law and with a source
    (treeProb : TreeProb) (source : NeedSourceChange) (zeroTree : NeedZeroBound)
    (coarse : NeedCoarse)
    -- proved with the limit family
    (lsolve : LineSolveStmt) (lshift : LineShiftStmt) (lcut : LineCutStmt) (oneside : OneSidedStmt)
    -- the statements on balanced inputs
    (shiftId : ShiftId) (shiftLaw : ShiftLaw) (shiftTail : ShiftTail) (walkAll : WalkAllStmt)
    (origins : ChangeOriginsStmt) (phase : PhaseChangeStmt)
    (needCount : NeedCountStmt) (needRestr : NeedRestrictionStmt) (needRet : NeedReturnStmt)
    (zeroExit : ZeroExitStmt) (critTail : CritTailStmt)
    (tailMoment : TailMomentStmt) (critOne : CritOneStmt) (errBound : ErrBoundStmt)
    (normAttain : NormAttainStmt) (recordAn : RecordAnalysisStmt) (records : RecordsExistStmt)
    (recordsHyp : RecordsScaleHypStmt) (recordsRate : RecordsRateStmt) (move : MoveStmt)
        (anchors : AnchorGridStmt)
    (step : StepStmt) (small : SmallOriginStmt) (box : BoxBoundStmt) (glue : LinearGlueStmt)
    (cutLoc : CutLocStmt) (pieceSup : PieceSupStmt) (indep : PieceIndepStmt)
    (moment : MomentStmt) (endSign : EndSignStmt) (gap : GapStmt) (shoot : ShootStmt)
    (zeroCount : ZeroCountStmt) (critTwo : CritTwoStmt) :
    WalkStmt ∧ ChangeOrigins ∧ PhaseChange ∧ CritOne ∧ CritTwo ∧ BoxBound ∧ UniformMoment ∧
      RecordsExist ∧ RecordsScaleHyp ∧ RecordsRate := by
  have hwalk : WalkStmt := walkAll good shiftId
  have horig : ChangeOrigins := origins good shiftId shiftLaw shiftTail
  have hphase : PhaseChange := phase hwalk shiftLaw shiftTail
  have hcount : NeedCount := needCount first
  have hexit : ZeroExit := zeroExit sampler joint hcount
  have htail : CritTail := critTail source hexit treeProb
  have hone : CritOne := critOne lshift htail tailMoment
  have hbox : BoxBound :=
    box move anchors step small horig coarse lsolve lshift lcut oneside
  have hunif : UniformMoment :=
    moment good restr lshift lcut linear glue cutLoc pieceSup indep hbox lsolve
  have hshoot : Shoot := shoot good endSign gap shiftTail
  have hzc : ZeroCount := zeroCount hwalk shiftLaw hshoot hbox lshift
  have htwo : CritTwo :=
    critTwo hzc (needRet good zero ret) (needRestr restrict)
  have herr : ErrBound := errBound source zeroTree treeProb
  have hattain : NormAttain := normAttain lshift herr
  exact ⟨hwalk, horig, hphase, hone, htwo, hbox, hunif, records hattain recordAn hone,
    recordsHyp hattain, recordsRate hone⟩

end ArwHyper
