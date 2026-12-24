/-
The statements of `D4/Stage3/Statements3.lean`, proved with no hypothesis:
`D4.thirdStage_proved : ThirdStage`.  In file and folder names, `Stage3` is this third group
of statements, proved after `D4.main_theorem` and the statements of `D4/Stage2/`.
-/
import D4.Stage3.Root
import D4.Stage3.Proofs.LC2_meanLimit
import D4.Stage3.Proofs.LC3_constant
import D4.Stage3.Proofs.LC4_shift
import D4.Stage3.Proofs.GB0_gaussBounded
import D4.Stage3.Proofs.PT1_site
import D4.Stage3.Proofs.PT2_gauss
import D4.Stage3.Proofs.SH1a_scaleLaw
import D4.Stage3.Proofs.SH1b_pairBounds
import D4.Stage3.Proofs.SH1c_smallVar
import D4.Stage3.Proofs.SH2a_latticeBound
import D4.Stage3.Proofs.SH2b_limitBound
import D4.Stage3.Proofs.SH2c_pinnedBound
import D4.Stage3.Proofs.SH3_shrink
import D4.Stage3.Proofs.SC1_scaling
import D4.Stage3.Proofs.SC2_large
import D4.Stage3.Proofs.UM1_uniform
import D4.Stage3.Proofs.CN1_lipschitz
import D4.Stage3.Proofs.CN2_gaussExp
import D4.Stage3.Proofs.CN3_transfer
import D4.Stage3.Proofs.CN4_tail
import D4.Stage3.Proofs.CN5_twoRegime
import D4.Stage3.Proofs.RT1_l2
import D4.Stage3.Proofs.RT2_as

namespace D4

/-- The statements of `ThirdStage`, without hypotheses. -/
theorem thirdStage_proved : ThirdStage :=
  thirdStage_of_pieces LC2_meanLimit_holds LC3_constant_holds LC4_shift_holds
    GB0_gaussBounded_holds PT1_site_holds PT2_gauss_holds
    SH1a_scaleLaw_holds SH1b_pairBounds_holds SH1c_smallVar_holds
    SH2a_latticeBound_holds SH2b_limitBound_holds SH2c_pinnedBound_holds
    SH3_shrink_holds SC1_scaling_holds SC2_large_holds UM1_uniform_holds
    CN1_lipschitz_holds CN2_gaussExp_holds CN3_transfer_holds CN4_tail_holds
    CN5_twoRegime_holds RT1_l2_holds RT2_as_holds

end D4
