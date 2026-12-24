/-
For the stochastic sandpile on `ℤ^d`, `d ≥ 2`: the driven density is the fixation threshold, and the
strict lower bound holds for the threshold. From the proved pieces, with no hypothesis left.
-/
import HighDim.Ident.Root
import HighDim.Strict.Theorem
import HighDim.Ident.SOdoPiece
import HighDim.Ident.WeavePiece
import HighDim.Ident.ShiftFresh
import HighDim.Ident.P3
import HighDim.Ident.ThreeStagePiece
import HighDim.Ident.TerminalPiece
import HighDim.Ident.HighPiece
import HighDim.Ident.SsmFactsPiece
import HighDim.Ident.SsmTransfer
import HighDim.Ident.T5Gen
import HighDim.Ident.CondGen
import HighDim.Ident.GrowGen
import HighDim.Ident.SsmTuple
import HighDim.Ident.SubPiece
import HighDim.Ident.ExitPiece
import HighDim.Ident.ChainPiece
import HighDim.Ident.SuperProb
import HighDim.Ident.SuperLimit
import HighDim.Ident.SuperAsm

namespace ArwHighDim

theorem identPieces : IdentPieces where
  odoP := SOdoPiece_holds
  weaveP := WeavePiece_holds
  shiftFresh := ShiftFresh_holds
  parity := ParityPiece_holds
  three := ThreeStagePiece_holds
  terminal := TerminalPiece_holds
  high := HighPiece_holds
  facts := SsmFactsPiece_holds
  transfer := SsmTransfer_holds
  t5 := T5Gen_holds
  cond := CondGen_holds
  grow := GrowGen_holds
  tuple := SsmTuple_holds
  sub := SubPiece_holds
  exit := ExitPiece_holds
  chain := ChainPiece_holds
  superProb := SuperProb_holds
  superLimit := SuperLimit_holds
  superAsm := SuperAsm_holds

/-- The driven density is the fixation threshold, `d ≥ 2`. -/
theorem identSSM_holds : IdentSSM := identSSM_of identPieces

/-- Fixation below the strict lower bound, and the bound for the threshold, `d ≥ 2`. -/
theorem strictTwo_holds : StrictFixationTwo ∧ StrictBoundTwo :=
  strictTwo_of identPieces Strict.drivenSSMStrict_holds.2

end ArwHighDim
