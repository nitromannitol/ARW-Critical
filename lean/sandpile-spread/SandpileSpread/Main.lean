/-
The theorem on the subcritical stochastic sandpile in dimensions `d ≥ 2`, without a premise.
-/
import SandpileSpread.Root
import SandpileSpread.BoxConcPiece
import SandpileSpread.BoxTailPiece
import SandpileSpread.TailPiece
import SandpileSpread.MomentsPiece
import SandpileSpread.ArrivePiece
import SandpileSpread.ConfineDetPiece
import SandpileSpread.ConfinePiece

namespace SandpileSpread

/-- Every step of `SandpileSpread/Pieces.lean` holds. -/
theorem spreadPieces : SpreadPieces where
  boxConc := BoxConcPiece_holds
  boxTail := BoxTailPiece_holds
  tail := TailPiece_holds
  moments := MomentsPiece_holds
  arrive := ArrivePiece_holds
  confineDet := ConfineDetPiece_holds
  confine := ConfinePiece_holds

/-- Theorem `t:main` of `spread.tex` for the stochastic sandpile, `d ≥ 2`: concentration of the
stationary density around `ρ_c`, the tail and the moments of the odometer below `ρ_c`, and
confinement. -/
theorem spreadSandpile_holds : SpreadSandpile := spreadSandpile_of spreadPieces

end SandpileSpread
