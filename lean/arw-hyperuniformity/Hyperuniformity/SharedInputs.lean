/-
The hypotheses of `root` which are statements of `ArwStacks`, proved by the theorems of that library.
After this file only the intermediate statements of this library are hypotheses.
-/
import Hyperuniformity.Reduction
import ArwStacks.AllMeasurable
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.ShiftAction
import ArwStacks.LeastExists
import ArwStacks.LeastSolves
import ArwStacks.LeastMonotone
import ArwStacks.Heredity
import ArwStacks.SelectionProb
import ArwStacks.ShiftBijection
import ArwStacks.InverseEquation
import ArwStacks.TerminalLawSourceFree
import ArwStacks.TerminalLawARW
import ArwStacks.Selection
import ArwStacks.FreshDirections
import ArwStacks.ChainFromOnes
import ArwStacks.PopStops
import ArwStacks.PopUnique
import ArwStacks.PopMeasurable
import ArwStacks.PopSelection
import ArwStacks.PopLaw
import ArwStacks.PopTail
import ArwStacks.PopCompare
import ArwStacks.BitLawsStationary
import ArwStacks.RestrictLaw
import ArwStacks.RestrictTransient
import ArwStacks.BNet
import ArwStacks.GreenBasic
import ArwStacks.GreenFreeAll
import ArwStacks.RestAll

open MeasureTheory ArwStacks

namespace ArwLower

theorem sharedUsed_holds : SharedUsed := by
  refine ⟨fun S ν => ?_, GridNetWalk_holds, fun d _ V => ?_⟩
  · have hm : AllMeasurable S.net := AllMeasurable_holds S.net
    have hc : CountCocycle.{0} := CountCocycle_holds
    have hsp : ShiftsPreserve S.net ν := ShiftsPreserve_holds S.net ν
    have hsa : ShiftAction S.net := ShiftAction_holds S.net hc
    have hsel : SelectionProb S.net ν := SelectionProb_holds
    have hbij : ShiftBijection S.net ν := ShiftBijection_holds hc hsp hm
    exact ⟨hm, hc, hsp, hsa, LeastExists_holds S.net ν, LeastSolves_holds S.net,
      LeastMonotone_holds S.net, Heredity_holds, hsel, hbij, InverseEquation_holds S.net ν,
      TerminalLawSourceFree_holds S.net ν hbij hm, TerminalLawARW_holds S.net,
      Selection_holds S.net ν hsa, FreshDirections_holds S.net ν hsel hm, ChainFromOnes_holds S.net,
      ⟨PopStops_holds S.net, PopUnique_holds S.net, PopMeasurable_holds S.net,
        PopSelection_holds S.net ν, PopLaw_holds S.net ν, PopTail_holds S.net, PopCompare_holds S.net⟩,
      BitLawsStationary_holds S.V, RestrictLaw_holds, RestrictTransient_holds⟩
  · exact GridTransient_holds d V

theorem restUsed_holds : RestUsed := by
  intro S ν
  have h := PartBRest_holds.{0, 0}.1 S.V S.A
  obtain ⟨hnet, hfr, hml⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := hnet S.net ν
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hfr, hml⟩

/-- The four theorems from the intermediate statements alone. -/
theorem root_of_pieces
    (pTimeZero : PieceTimeZero) (pLink : PieceLink) (pForced : PieceForced) (pUndo : PieceUndo)
    (pIter : PieceIter) (pRatio : PieceRatio) (pPath : PiecePath) (pExit : PieceExit)
    (pCov : PieceCov) (pMean : PieceMean) (pPenalty : PiecePenalty) (pSums : PieceSums)
    (pTransform : PieceTransform) (pMiss : PieceMiss) (pResponse : PieceResponse)
    (pReward : PieceReward) (pFinal : PieceFinal) (pLimit : PieceLimit) (pCubes : PieceCubes) :
    LimitExists ∧ VarianceLowerBound ∧ NotHyperuniform ∧ NotLittleO :=
  root sharedUsed_holds restUsed_holds GreenBasic_holds GreenFree_holds
    pTimeZero pLink pForced pUndo pIter pRatio pPath pExit pCov pMean pPenalty pSums pTransform
    pMiss pResponse pReward pFinal pLimit pCubes


end ArwLower
