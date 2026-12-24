/-
`PartBRest` put together from the proofs of its statements.
-/
import ArwStacks.RestRoot
import ArwStacks.RunStep
import ArwStacks.RunEnd
import ArwStacks.RunLaw
import ArwStacks.LetterF
import ArwStacks.RestZero
import ArwStacks.RestFresh
import ArwStacks.RestFlip
import ArwStacks.RestAdditions
import ArwStacks.RestCocycle
import ArwStacks.RestForwardBackward
import ArwStacks.RestLine
import ArwStacks.RestGreatest
import ArwStacks.RestMono
import ArwStacks.RestMeanStat
import ArwStacks.LetterG
import ArwStacks.RestCompose

open MeasureTheory

namespace ArwStacks

universe u v

theorem PartBRest_holds : PartBRest.{u, v} := by
  refine Rest.PartBRest_of_rows ⟨fun V _ _ A _ _ _ net ν => ?_,
      fun n => ⟨LineProb_holds n, LineTree_holds n⟩⟩
    Rest.PieceRunStep_holds Rest.PieceRunEnd_holds Rest.PieceRunLaw_holds
    Rest.PieceLetterF_holds Rest.PieceLetterG_holds
  exact ⟨FreshFutureIID_holds net, ZeroAtZero_holds net, MeanJumpsStationary_holds net ν,
    AdditionsPreserve_holds net ν, AdditionCocycle_holds net ν,
    ForwardBackward_of net ν (ZeroAtZero_holds net) (AdditionCocycle_holds net ν)
      (AdditionsPreserve_holds net ν),
    GreatestBackward_holds net ν, FlipOneBit_holds net, OrdinaryCompose_holds net ν,
    GevMonoZeroBits_holds net⟩

end ArwStacks
