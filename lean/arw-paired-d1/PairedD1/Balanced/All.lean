/-
Section 5 and l.934: the conclusions follow from the steps and from what other sections give.
-/

import PairedD1.Balanced.Statements

namespace ArwHyper

theorem row2_root {𝓜 : Set Model}
    -- statements on sampling, counts and the line with a source
    (good : GoodAE 𝓜) (sampler : SamplerPi 𝓜) (hcount : NeedCount 𝓜)
    (zero : ZeroBound) (ret : ReturnIneq 𝓜) (linear : GlueLinear)
    (restr : Restriction) (joint : ZeroJoint 𝓜)
    -- under the tree law and with a source
    (treeProb : TreeProb 𝓜) (source : NeedSourceChange 𝓜) (zeroTree : NeedZeroBound 𝓜)
    (coarse : NeedCoarse 𝓜)
    -- proved with the limit family
    (lsolve : LineSolveStmt 𝓜) (lshift : LineShiftStmt 𝓜) (lcut : LineCutStmt 𝓜) (oneside : OneSidedStmt 𝓜)
    (shiftId : ShiftId) (shiftLaw : ShiftLaw 𝓜) (shiftTail : ShiftTail 𝓜) (walkAll : WalkAllStmt 𝓜)
    (origins : ChangeOriginsStmt 𝓜) (phase : PhaseChangeStmt 𝓜)
    (needRet : NeedReturnStmt 𝓜)
    (zeroExit : ZeroExitStmt 𝓜) (critTail : CritTailStmt 𝓜)
    (tailMoment : TailMomentStmt) (critOne : CritOneStmt 𝓜) (errBound : ErrBoundStmt 𝓜)
    (normAttain : NormAttainStmt 𝓜) (recordAn : RecordAnalysisStmt) (records : RecordsExistStmt 𝓜)
    (recordsHyp : RecordsScaleHypStmt 𝓜) (recordsRate : RecordsRateStmt 𝓜) (move : MoveStmt 𝓜) (anchors : AnchorGridStmt 𝓜)
    (step : StepStmt 𝓜) (small : SmallOriginStmt 𝓜) (box : BoxBoundStmt 𝓜) (glue : LinearGlueStmt 𝓜)
    (cutLoc : CutLocStmt 𝓜) (pieceSup : PieceSupStmt 𝓜) (indep : PieceIndepStmt 𝓜)
    (moment : MomentStmt 𝓜) (endSign : EndSignStmt 𝓜) (gap : GapStmt 𝓜) (shoot : ShootStmt 𝓜)
    (zeroCount : ZeroCountStmt 𝓜) (critTwo : CritTwoRowStmt 𝓜) :
    WalkStmt 𝓜 ∧ ChangeOrigins 𝓜 ∧ PhaseChange 𝓜 ∧ CritOne 𝓜 ∧ CritTwoRow 𝓜 ∧ BoxBound 𝓜 ∧ UniformMoment 𝓜 ∧
      RecordsExist 𝓜 ∧ RecordsScaleHyp 𝓜 ∧ RecordsRate 𝓜 := by
  have hwalk : WalkStmt 𝓜 := walkAll good shiftId
  have horig : ChangeOrigins 𝓜 := origins good shiftId shiftLaw shiftTail
  have hphase : PhaseChange 𝓜 := phase hwalk shiftLaw shiftTail
  have hexit : ZeroExit 𝓜 := zeroExit sampler joint hcount
  have htail : CritTail 𝓜 := critTail source hexit treeProb
  have hone : CritOne 𝓜 := critOne lshift htail tailMoment
  have hbox : BoxBound 𝓜 :=
    box move anchors step small horig coarse lsolve lshift lcut oneside
  have hunif : UniformMoment 𝓜 :=
    moment good restr lshift lcut linear glue cutLoc pieceSup indep hbox lsolve
  have hshoot : Shoot 𝓜 := shoot good endSign gap shiftTail
  have hzc : ZeroCount 𝓜 := zeroCount hwalk shiftLaw hshoot hbox lshift
  have htwo : CritTwoRow 𝓜 :=
    critTwo hzc (needRet good zero ret)
  have herr : ErrBound 𝓜 := errBound source zeroTree treeProb
  have hattain : NormAttain 𝓜 := normAttain lshift herr
  exact ⟨hwalk, horig, hphase, hone, htwo, hbox, hunif, records hattain recordAn hone,
    recordsHyp hattain, recordsRate hone⟩

end ArwHyper

#print axioms ArwHyper.row2_root
