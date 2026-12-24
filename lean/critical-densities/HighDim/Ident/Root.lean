/-
`sd:prop:ident` for the stochastic sandpile in `d ≥ 2`, and `t:strict` for `d ≥ 2`, from the pieces.
The statements already proved for activated random walk and for the finite chain are used here.
-/
import HighDim.Ident.Pieces
import ArwPoint.Main
import ArwStacks.SharedAll

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal

namespace ArwHighDim

/-- The pieces of Pieces.lean from which the two theorems follow. -/
structure IdentPieces : Prop where
  odoP : SOdoPiece
  weaveP : WeavePiece
  shiftFresh : ShiftFresh
  parity : ParityPiece
  three : ThreeStagePiece
  terminal : TerminalPiece
  high : HighPiece
  facts : SsmFactsPiece
  transfer : SsmTransfer
  t5 : T5Gen
  cond : CondGen
  grow : GrowGen
  tuple : SsmTuple
  sub : SubPiece
  exit : ExitPiece
  chain : ChainPiece
  superProb : SuperProb
  superLimit : SuperLimit
  superAsm : SuperAsm

theorem odo_of (I : IdentPieces) : SOdoBasics :=
  I.odoP firstHalf.arrowPush firstHalf.jumpsLeWalk WalkMgf_holds I.weaveP

theorem grow_ssm (I : IdentPieces) : ∀ (d : ℕ) [NeZero d], 2 ≤ d → Grow (ssmModel d) := by
  intro d _ hd
  have hf : ModelFacts (ssmModel d) := I.facts (odo_of I) d (by omega)
  have htr := I.transfer I.weaveP growPieces.eventMeasLocal growPieces.t5Cover d (by omega)
  have hhigh : HighFor (ssmModel d) :=
    I.high (odo_of I) firstHalf.walkConc firstHalf.jumpsLeWalk firstHalf.fillAbelian I.weaveP
      I.shiftFresh (I.parity firstHalf.walkConc StackPattern_holds) (I.three firstHalf.fillAbelian)
      (I.terminal I.weaveP) d (by omega)
  have ht5 : T5ProbFor (ssmModel d) := I.t5 d hd _ hf (fun _ => rfl) hhigh htr.2
  have hcond : CondListFor (ssmModel d) :=
    I.cond firstHalf.dirLpProb firstHalf.stepDirProb firstHalf.fluctDirProb
      (growPieces.poissonPot stageOne.greenBasic) d hd _ hf ht5
  exact I.grow pdePieces.interp growPieces.diagExtract
    (blockCompact stageOne firstHalf pdePieces compactPieces) (blockPde pdePieces)
    (growPieces.limitData growPieces.faceLimits growPieces.etaLimit) growPieces.facesCover
    (growPieces.growMax growPieces.weakMax growPieces.posPropagate) d (by omega) _ hf htr.1 hcond

theorem ssmTuple_of (I : IdentPieces) : SsmTupleC :=
  I.tuple I.weaveP (killedPieces.killedTuple killedPieces.tupleBalance killedPieces.subStab)

theorem subFix_of (I : IdentPieces) : SubFix := by
  intro d _ hd ρ hρ hc r hr
  exact I.sub (odo_of I) (ssmTuple_of I) d hd ρ (grow_ssm I d hd ρ hρ hc) r hr

theorem superNoFix_of (I : IdentPieces) : SuperNoFix := by
  intro d _ hd ρ hρ hc r hr
  have hchain : ChainC := I.chain (odo_of I) (ssmTuple_of I)
  have hprob : SuperProbC := I.superProb firstHalf.walkConc firstHalf.jumpsLeWalk
    stageOne.greenBasic I.weaveP (odo_of I)
  have hlim : SuperLimitC :=
    I.superLimit (odo_of I) (ssmTuple_of I) firstHalf.dirLpProb
      (growPieces.poissonPot stageOne.greenBasic)
      (blockCompact stageOne firstHalf pdePieces compactPieces)
  exact I.superAsm (odo_of I) (I.exit (odo_of I)) hchain hprob hlim d hd ρ hρ.1 (grow_ssm I d hd ρ hρ hc) r hr

theorem identSSM_of (I : IdentPieces) : IdentSSM := by
  intro d _ hd ρ hρ hc
  have hle : ∀ r ∈ {r : ℝ≥0 | SFixates d r}, r ≤ ρ.toNNReal := by
    intro r hr
    refine le_of_not_gt fun h => ?_
    exact superNoFix_of I d hd ρ hρ hc r (Real.toNNReal_lt_iff_lt_coe hρ.1 |>.1 h) hr
  have key : rhoCS d = ρ.toNNReal := by
    refine le_antisymm (csSup_le' hle) (le_of_not_gt fun h => ?_)
    obtain ⟨r, h1, h2⟩ := exists_between h
    have hr : SFixates d r :=
      subFix_of I d hd ρ hρ hc r (Real.lt_toNNReal_iff_coe_lt.1 h2)
    exact absurd (le_csSup ⟨ρ.toNNReal, hle⟩ hr) (not_le.2 h1)
  rw [key, Real.coe_toNNReal ρ hρ.1]

/-- The driven density exists (`sd:prop:thermo`, proved). -/
theorem exists_driven (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates d (fun _ => parityBits) ρ := by
  obtain ⟨ρ, hρ, r, hr, hconv⟩ := FirstSSM_proved d (by omega)
  exact ⟨ρ, hρ, ThermoSSM_holds d (by omega) ρ hρ r hr hconv⟩

theorem strictTwo_of (I : IdentPieces) (hs : DrivenSSMStrict) :
    StrictFixationTwo ∧ StrictBoundTwo := by
  constructor
  · intro d hd r hr
    have : NeZero d := ⟨by omega⟩
    obtain ⟨ρ, hρ, hc⟩ := exists_driven d hd
    exact subFix_of I d hd ρ hρ hc r (lt_of_lt_of_le hr (hs d hd ρ hρ hc))
  · intro d hd
    have : NeZero d := ⟨by omega⟩
    obtain ⟨ρ, hρ, hc⟩ := exists_driven d hd
    rw [← identSSM_of I d hd ρ hρ hc]
    exact hs d hd ρ hρ hc

end ArwHighDim
