/-
Theorem `t:main` of `spread.tex` for the stochastic sandpile, `d ≥ 2`, from the statements of
`SandpileSpread/Pieces.lean`.

The driven density, its equality with `ρ_c`, `p:grow` and the strict lower bound for `ρ_c` are
theorems of critical-densities; the bound on empty paths is the one of the point source.
-/
import SandpileSpread.Pieces
import SandpilePoint.Main

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-- The statements of `SandpileSpread/Pieces.lean` with the suffix `Piece`. -/
structure SpreadPieces : Prop where
  boxConc : BoxConcPiece
  boxTail : BoxTailPiece
  tail : TailPiece
  moments : MomentsPiece
  arrive : ArrivePiece
  confineDet : ConfineDetPiece
  confine : ConfinePiece

/-- The steps give the theorem. -/
theorem spreadSandpile_of (I : SpreadPieces) : SpreadSandpile := by
  intro d _ hd
  obtain ⟨hpos, hle, -⟩ := mainSandpile_holds d hd
  obtain ⟨ρ, hρ, hc⟩ := exists_driven d hd
  have e : ρ = (rhoCS d : ℝ) := identSSM_holds d hd ρ hρ hc
  rw [e] at hρ hc
  have odo : SOdoBasics := odo_of identPieces
  have bt : BoxTailS d :=
    I.boxTail odo (ssmTuple_of identPieces) d (by omega) (grow_ssm identPieces d hd _ hρ hc)
  have tail : OdometerTailS d := I.tail odo d bt
  have empty : EmptyPathFor (wovenModel d) :=
    blockEmpty sandpilePieces d hd _ hρ (by exact_mod_cast hpos) hc
  exact ⟨hpos, hle, I.boxConc d _ hc, tail, I.moments d tail,
    I.confine (blockMap sandpilePieces) (I.confineDet identPieces.weaveP (I.arrive identPieces.weaveP))
      d empty bt⟩

end SandpileSpread
