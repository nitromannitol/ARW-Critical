/-
The root: `MainARW` from the pieces of `PiecesB`, the statements of `StageOne`,
the statements of `FirstHalf`, and the density theorem.
-/
import ArwPoint.PiecesB
import ArwStacks.Statements
import ArwDensity.DensityConjectureFinal

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

/-- Statements of the stacks library which are used here. -/
structure StageOne : Prop where
  firstARW : FirstARW
  thermoARW : ThermoARW
  greenBasic : GreenBasic
  greenPointwise : GreenPointwise
  harmDiff : HarmDiff
  restriction : Restriction

/-- Statements on the walks, the instruction lists and the density. -/
structure FirstHalf : Prop where
  arrowPush : ArrowPush
  jumpsLeWalk : JumpsLeWalk
  walkConc : WalkConc
  highARW : HighARW
  dirLpProb : DirLpProb
  dirLpBound : DirLpBound
  stepDirProb : StepDirProb
  fluctDirProb : FluctDirProb
  fillAbelian : FillAbelian
  fillShift : FillShift
  rhoEq : RhoEqARW

/-- The pieces of the limit equation. -/
structure PdePieces : Prop where
  interp : InterpProps
  limitBounds : LimitBounds
  testSet : TestSet
  facesOutside : FacesOutside
  stepApprox : StepApprox
  weakDir : WeakDir
  lapByParts : LapByParts
  potByParts : PotByParts
  riemann : RiemannSum
  taylorLap : TaylorLap
  supportInside : SupportInside
  cubeRiemann : CubeRiemann
  distPde : DistPde
  etaRho : EtaRho
  cutLap : CutLap
  secondDeriv : SecondDeriv
  levelSet : LevelSet
  zeroSet : ZeroSet
  pdeAsm : PdeAsm

/-- The pieces of `p:grow`. -/
structure GrowPieces : Prop where
  eventMeasLocal : EventMeasLocal
  diagExtract : DiagExtract
  poissonPot : PoissonPot
  t5Cover : T5Cover
  t5Prob : T5Prob
  condList : CondList
  faceLimits : FaceLimits
  etaLimit : EtaLimit
  limitData : LimitData
  facesCover : FacesCover
  weakMax : WeakMax
  posPropagate : PosPropagate
  growMax : GrowMax
  growAsm : GrowAsm

/-- The pieces of compactness. -/
structure CompactPieces : Prop where
  discreteMax : DiscreteMax
  oscInterior : OscInterior
  nearOutside : NearOutside
  equicont : Equicont
  asymArzela : AsymArzela
  compactAsm : CompactAsm

/-- The pieces of the empty paths. -/
structure EmptyPieces : Prop where
  capStab : CapStab
  capBalance : CapBalance
  capPair : CapPair
  capBarrier : CapBarrier
  dkProb : DKProb
  dkDet : DKDet
  cover : Cover
  vitali : VitaliChain
  peierls : Peierls
  emptyAsm : EmptyAsm

/-- The pieces of the killed odometer. -/
structure KilledPieces : Prop where
  boxFinite : BoxFinite
  tupleBalance : TupleBalance
  subStab : SubStab
  killedTuple : KilledTuple
  stabCongr : StabCongr
  shiftInv : ShiftInv
  globalBound : GlobalBound
  greenSums : GreenSums
  readAzuma : ReadAzuma
  readStab : ReadStab
  globalNoise : GlobalNoise
  testC2 : TestC2
  killedBox : KilledBox
  killedCompact : KilledCompact
  killedEq : KilledEq
  profileSolves : ProfileSolves
  boundedNear0 : BoundedNear0
  puncturedMax : PuncturedMax
  singularUnique : SingularUnique
  killedAsm : KilledAsm

/-- The pieces of finiteness and the main theorem. -/
structure MainPieces : Prop where
  noExit : NoExit
  pathOut : PathOut
  finite : FiniteStab
  walkMono : WalkMono
  smallBall : SmallBall
  noCross : NoCross
  mainAsm : MainAsm

theorem blockPde (P : PdePieces) : PdeC :=
  P.pdeAsm P.interp P.limitBounds P.testSet P.facesOutside (P.weakDir P.interp P.stepApprox)
    (P.distPde P.interp P.lapByParts P.potByParts P.riemann P.taylorLap P.supportInside
      P.cubeRiemann)
    (P.etaRho P.interp P.supportInside) (P.zeroSet P.cutLap P.secondDeriv P.levelSet)

theorem blockCompact (S : StageOne) (F : FirstHalf) (P : PdePieces) (C : CompactPieces) :
    CompactC :=
  C.compactAsm P.interp P.limitBounds
    (C.equicont (C.oscInterior F.dirLpBound S.greenBasic S.harmDiff S.restriction)
      (C.nearOutside F.dirLpBound S.greenBasic S.restriction C.discreteMax))
    C.asymArzela

theorem blockCondList (S : StageOne) (F : FirstHalf) (G : GrowPieces) : CondListC :=
  G.condList F.dirLpProb F.stepDirProb F.fluctDirProb F.arrowPush (G.poissonPot S.greenBasic)
    (G.t5Prob F.highARW G.t5Cover)

theorem blockGrow (S : StageOne) (F : FirstHalf) (P : PdePieces) (C : CompactPieces)
    (G : GrowPieces) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam) :=
  G.growAsm P.interp G.eventMeasLocal G.diagExtract (blockCondList S F G) (blockCompact S F P C)
    (blockPde P) (G.limitData G.faceLimits G.etaLimit) G.facesCover
    (G.growMax G.weakMax G.posPropagate)

theorem blockEmpty (S : StageOne) (F : FirstHalf) (P : PdePieces) (C : CompactPieces)
    (G : GrowPieces) (E : EmptyPieces) (K : KilledPieces) : EmptyPathC := fun d _ hd lam hlam =>
  have boxFin := K.boxFinite F.walkConc F.jumpsLeWalk F.arrowPush
  E.emptyAsm
    (E.cover
      (E.dkProb E.capStab (E.capBalance E.capStab) (E.capPair E.capStab) E.capBarrier)
      (E.dkDet K.subStab E.capStab) boxFin K.subStab K.shiftInv (K.killedTuple K.tupleBalance K.subStab)
      K.stabCongr)
    E.vitali E.peierls d (by omega) lam hlam (blockGrow S F P C G d hd lam hlam)

theorem blockKilled (S : StageOne) (F : FirstHalf) (P : PdePieces) (C : CompactPieces)
    (G : GrowPieces) (K : KilledPieces) : KilledC :=
  have boxFin := K.boxFinite F.walkConc F.jumpsLeWalk F.arrowPush
  have global := K.globalBound S.greenBasic F.walkConc F.jumpsLeWalk F.arrowPush
  have sums := K.greenSums S.greenBasic S.greenPointwise
  have tuple := K.killedTuple K.tupleBalance K.subStab
  have box := K.killedBox P.interp G.etaLimit K.shiftInv tuple K.stabCongr (blockCondList S F G)
    (blockCompact S F P C) (blockPde P)
  K.killedAsm global sums (K.globalNoise K.readAzuma K.readStab boxFin) boxFin K.testC2
    G.diagExtract (K.killedCompact box global sums boxFin)
    (K.killedEq P.interp P.lapByParts P.riemann P.taylorLap sums tuple)
    (K.singularUnique K.profileSolves K.boundedNear0 (K.puncturedMax G.weakMax))

/-- The interior statements of the text for activated random walk. -/
theorem blockInner (S : StageOne) (F : FirstHalf) (P : PdePieces) (C : CompactPieces)
    (G : GrowPieces) (E : EmptyPieces) (K : KilledPieces) : InnerARW := fun d _ hd lam hlam =>
  ⟨blockCompact S F P C d (by omega) _, blockPde P d (by omega) _,
    blockGrow S F P C G d hd lam hlam,
    blockEmpty S F P C G E K d hd lam hlam, blockKilled S F P C G K d hd lam hlam⟩

theorem blockMainC (S : StageOne) (F : FirstHalf) (P : PdePieces) (C : CompactPieces)
    (G : GrowPieces) (E : EmptyPieces) (K : KilledPieces) (M : MainPieces) : MainC :=
  have boxFin := K.boxFinite F.walkConc F.jumpsLeWalk F.arrowPush
  have empty := blockEmpty S F P C G E K
  have killed := blockKilled S F P C G K
  have fin := M.finite empty F.walkConc S.greenBasic F.jumpsLeWalk F.arrowPush boxFin M.pathOut
    M.noExit
  have small := M.smallBall F.walkConc S.greenBasic S.greenPointwise F.fillAbelian F.fillShift
    F.arrowPush M.walkMono boxFin
  M.mainAsm fin small (M.noCross empty killed K.profileSolves M.pathOut boxFin) killed
    K.profileSolves M.noExit boxFin

/-- The density of the stationary chains is `ρ_c`. -/
theorem concentrates_rhoC (S : StageOne) (F : FirstHalf) (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) : Concentrates d (arwModel d lam).nu (rhoC d lam) := by
  obtain ⟨ρ, hρ, r, hr, h⟩ := S.firstARW d hd lam hlam
  have hc : Concentrates d (fun _ => iidBits fun _ => lam / (1 + lam)) ρ :=
    S.thermoARW d hd lam hlam ρ hρ r hr h
  have e := F.rhoEq d (by omega) lam hlam ρ hρ hc
  rw [e] at hc
  exact hc

theorem mainARW_of_pieces (S : StageOne) (F : FirstHalf) (P : PdePieces) (C : CompactPieces)
    (G : GrowPieces) (E : EmptyPieces) (K : KilledPieces) (M : MainPieces) : MainARW := by
  intro d lam hd hlam
  have : NeZero d := ⟨by omega⟩
  have h := density_conjecture_holds d lam (by omega) hlam
  exact ⟨h.1, h.2.1, blockMainC S F P C G E K M d hd lam hlam h.1 h.2.1
    (concentrates_rhoC S F d hd lam hlam)⟩

end ArwPoint
