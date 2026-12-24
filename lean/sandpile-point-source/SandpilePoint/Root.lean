/-
Theorem `main` of the point source for the stochastic sandpile in `d ≥ 2`, from the statements of
SandpilePoint/Pieces.lean. The statements already proved in the libraries ArwPoint and HighDim are
used here. Positivity of the critical density is the lower bound of `strictTwo_holds`.
-/
import SandpilePoint.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

/-- The statements of SandpilePoint/Pieces.lean with the suffix `Piece`. -/
structure SandpilePieces : Prop where
  wovenMap : WovenMapPiece
  wovenLaw : WovenLawPiece
  fillFresh : FillFreshPiece
  entryIndep : EntryIndepPiece
  readAzuma : ReadAzumaPiece
  modelFacts : ModelFactsPiece
  high : HighWPiece
  boxFinite : BoxFinitePiece
  globalBound : GlobalBoundPiece
  globalNoise : GlobalNoisePiece
  killedBox : KilledBoxPiece
  killedCompact : KilledCompactPiece
  killed : KilledPiece
  capBalance : CapBalancePiece
  capPair : CapPairPiece
  dkProb : DKProbPiece
  cover : CoverPiece
  peierls : PeierlsPiece
  emptyPath : EmptyPathPiece
  finite : FinitePiece
  smallBall : SmallBallPiece
  noCross : NoCrossPiece
  main : MainPiece
  readBack : ReadBackPiece
  mainBack : MainBackPiece

/-! ## What the libraries give -/

theorem sOdoBasics : SOdoBasics := odo_of identPieces

theorem highSSM : HighSSM :=
  identPieces.high sOdoBasics firstHalf.walkConc firstHalf.jumpsLeWalk firstHalf.fillAbelian
    identPieces.weaveP identPieces.shiftFresh
    (identPieces.parity firstHalf.walkConc StackPattern_holds)
    (identPieces.three firstHalf.fillAbelian) (identPieces.terminal identPieces.weaveP)

theorem compactC : CompactC := blockCompact stageOne firstHalf pdePieces compactPieces

theorem pdeC : PdeC := blockPde pdePieces

theorem capStabC : CapStabC := emptyPieces.capStab

theorem killedTupleC : KilledTupleC :=
  killedPieces.killedTuple killedPieces.tupleBalance killedPieces.subStab

theorem greenSumsC : GreenSumsC :=
  killedPieces.greenSums stageOne.greenBasic stageOne.greenPointwise

theorem killedEqC : KilledEqC :=
  killedPieces.killedEq pdePieces.interp pdePieces.lapByParts pdePieces.riemann pdePieces.taylorLap
    greenSumsC killedTupleC

theorem singularUniqueC : SingularUniqueC :=
  killedPieces.singularUnique killedPieces.profileSolves killedPieces.boundedNear0
    (killedPieces.puncturedMax growPieces.weakMax)

/-- Stabilization for the woven lists is stabilization for activated random walk: the two models
differ in their laws only. -/
theorem stabilizes_iff {d : ℕ} [NeZero d] (N : ℕ) (M : ℝ) (R : ℕ) (ν0 : Site d → ℕ)
    (ω : Site d → ℕ → Instr d) (t : Tuple d) :
    Stabilizes (wovenModel d) N M R ν0 ω t ↔ Stabilizes (arwModel d 1) N M R ν0 ω t :=
  ⟨fun h => ⟨h.domain, h.seed, h.vanish, h.cap, h.balance, h.stab⟩,
    fun h => ⟨h.domain, h.seed, h.vanish, h.cap, h.balance, h.stab⟩⟩

theorem t5Cover_woven (d : ℕ) [NeZero d] (hd : 2 ≤ d) : T5CoverFor (wovenModel d) := by
  intro M hM R s hR hs z
  obtain ⟨F, hF, hcov⟩ := growPieces.t5Cover d (by omega) 1 M one_pos hM R s hR hs z
  exact ⟨F, hF, fun N ν0 ω t hst => hcov N ν0 ω t ((stabilizes_iff N M R ν0 ω t).1 hst)⟩

theorem eventMeasLocal_woven (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    EventMeasLocalFor (wovenModel d) := by
  intro M hM A R hA hR p ρ
  have e : growEventFor (wovenModel d) M A R p ρ = growEvent d 1 M A R p ρ := by
    ext ω
    exact exists_congr fun t => and_congr_left' (stabilizes_iff _ M R ω.1 ω.2 t)
  have h := growPieces.eventMeasLocal d (by omega) 1 one_pos M hM A R hA hR p ρ
  rw [e]
  exact h

/-! ## The blocks -/

variable (I : SandpilePieces)
include I

theorem blockMap : WovenMapW := I.wovenMap identPieces.weaveP

theorem blockFacts : WovenFactsW :=
  (I.wovenLaw identPieces.weaveP firstHalf.arrowPush (blockMap I)).1

theorem blockPush : ArrowPushW :=
  (I.wovenLaw identPieces.weaveP firstHalf.arrowPush (blockMap I)).2.1

theorem blockShift : ShiftInvW :=
  (I.wovenLaw identPieces.weaveP firstHalf.arrowPush (blockMap I)).2.2

theorem blockModel : ModelFactsW := I.modelFacts (blockFacts I) (blockPush I)

theorem blockCondList : CondListW := by
  intro d _ hd
  have hf := blockModel I d (by omega)
  have hhigh : HighFor (wovenModel d) :=
    I.high identPieces.weaveP sOdoBasics (blockMap I) highSSM d (by omega)
  exact identPieces.cond firstHalf.dirLpProb firstHalf.stepDirProb firstHalf.fluctDirProb
    (growPieces.poissonPot stageOne.greenBasic) d hd _ hf
    (identPieces.t5 d hd _ hf (fun _ => rfl) hhigh (t5Cover_woven d hd))

theorem blockGrow : GrowW := fun d _ hd =>
  identPieces.grow pdePieces.interp growPieces.diagExtract compactC pdeC
    (growPieces.limitData growPieces.faceLimits growPieces.etaLimit) growPieces.facesCover
    (growPieces.growMax growPieces.weakMax growPieces.posPropagate) d (by omega) _
    (blockModel I d (by omega))
    (eventMeasLocal_woven d hd) (blockCondList I d hd)

theorem blockBoxFinite : BoxFiniteW :=
  I.boxFinite firstHalf.walkConc firstHalf.jumpsLeWalk (blockPush I) (blockFacts I)

theorem blockGlobalBound : GlobalBoundW :=
  I.globalBound stageOne.greenBasic firstHalf.walkConc firstHalf.jumpsLeWalk (blockPush I)
    (blockFacts I)

theorem blockKilled : KilledW :=
  have box : KilledBoxW := I.killedBox pdePieces.interp growPieces.etaLimit (blockFacts I)
    (blockShift I) killedPieces.shiftInv killedTupleC killedPieces.stabCongr (blockCondList I)
    compactC pdeC
  I.killed (blockFacts I) (blockGlobalBound I) greenSumsC
    (I.globalNoise I.readAzuma killedPieces.readStab (blockBoxFinite I)) (blockBoxFinite I)
    killedPieces.testC2 growPieces.diagExtract
    (I.killedCompact box (blockGlobalBound I) greenSumsC (blockBoxFinite I)) killedEqC
    singularUniqueC

theorem blockEmpty : EmptyPathW := fun d _ hd =>
  have balance := I.capBalance capStabC I.entryIndep (blockFacts I)
  have pair := I.capPair capStabC I.entryIndep (blockFacts I)
  I.emptyPath
    (I.cover (blockFacts I)
      (I.dkProb capStabC (blockFacts I) balance pair emptyPieces.capBarrier)
      (emptyPieces.dkDet killedPieces.subStab capStabC) (blockBoxFinite I) killedPieces.subStab
      (blockShift I) killedPieces.shiftInv killedTupleC killedPieces.stabCongr)
    emptyPieces.vitali (I.peierls (blockFacts I)) d (by omega) (blockGrow I d hd)

theorem blockMain : MainW :=
  have fin : FiniteW := I.finite (blockEmpty I) firstHalf.walkConc stageOne.greenBasic
    firstHalf.jumpsLeWalk (blockPush I) (blockBoxFinite I) mainPieces.pathOut mainPieces.noExit
  have fresh : FillFreshW := I.fillFresh identPieces.shiftFresh identPieces.weaveP
    firstHalf.arrowPush (blockMap I) (blockFacts I) firstHalf.fillAbelian
  have small : SmallBallW := I.smallBall (blockFacts I) firstHalf.walkConc stageOne.greenBasic
    stageOne.greenPointwise firstHalf.fillAbelian fresh (blockPush I) mainPieces.walkMono
    (blockBoxFinite I)
  have cross : NoCrossW := I.noCross (blockFacts I) (blockEmpty I) (blockKilled I)
    killedPieces.profileSolves mainPieces.pathOut (blockBoxFinite I)
  I.main (blockFacts I) fin small cross (blockKilled I) killedPieces.profileSolves mainPieces.noExit
    (blockBoxFinite I)

/-- **Theorem `main` for the stochastic sandpile in `d ≥ 2`, without a premise.** -/
theorem mainSandpile_of_pieces : MainSandpile := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ρ, hρ, hc⟩ := exists_driven d hd
  have e : ρ = (rhoCS d : ℝ) := identSSM_holds d hd ρ hρ hc
  rw [e] at hρ hc
  have hpos : (0 : ℝ) < rhoCS d := by
    refine lt_of_lt_of_le ?_ (strictTwo_holds.2 d hd)
    have h2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have : (0 : ℝ) < (3 / 4 - Real.log 2) / (36 * d) := by
      apply div_pos <;> linarith
    unfold lowerBound
    linarith
  exact ⟨by exact_mod_cast hpos, by exact_mod_cast hρ.2,
    I.mainBack (blockMap I) (I.readBack identPieces.weaveP) d _
      (blockMain I d hd _ hρ hpos hc)⟩

/-- The statement for the sandpile in lean/arw-point-source, whose premise is not used. -/
theorem mainSSM_of_pieces : MainSSM := fun _ => mainSandpile_of_pieces I

end SandpilePoint

