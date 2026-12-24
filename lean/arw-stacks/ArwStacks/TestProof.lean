/-
The decoupling of the test function, for activated random walk and for the stochastic sandpile:
the steps of `S1` and the statements of `Sampler` and `Green` are put together with `S1Root`.
-/
import ArwStacks.S1Root
import ArwStacks.AllMeasurable
import ArwStacks.BNet
import ArwStacks.BitLawsStationary
import ArwStacks.CountCocycle
import ArwStacks.GreenBasic
import ArwStacks.InvExplore
import ArwStacks.InvGreen
import ArwStacks.InvRoot
import ArwStacks.InvSolves
import ArwStacks.InvTail
import ArwStacks.InvTransfer
import ArwStacks.LeastExists
import ArwStacks.LeastMonotone
import ArwStacks.LeastRestrict
import ArwStacks.MeanJumps
import ArwStacks.PopCompare
import ArwStacks.PopLaw
import ArwStacks.PopStops
import ArwStacks.PopTail
import ArwStacks.RestrictIndep
import ArwStacks.RestrictLaw
import ArwStacks.S1a
import ArwStacks.S1b1
import ArwStacks.S1b2
import ArwStacks.S1b3
import ArwStacks.S1c1
import ArwStacks.S1c2
import ArwStacks.S1d1
import ArwStacks.S1d2
import ArwStacks.S1e
import ArwStacks.S1f
import ArwStacks.ShiftBijection
import ArwStacks.ShiftsPreserve
import ArwStacks.TerminalLawSourceFree
import ArwStacks.ZeroBitTest

open MeasureTheory

namespace ArwStacks

universe u v

theorem InverseEstimate_holds : InverseEstimate.{u, v} :=
  InverseEstimate_of InvExplore_holds InvTail_holds InvGreen_holds
    (InvSolves_holds InvExplore_holds InvGreen_holds) InvTransfer_holds
    fun _ _ _ L _ net =>
      letI : ∀ i, MeasurableSpace (L i) := fun _ => ⊤
      ZeroBitTest_holds net

theorem s1Rows : S1Rows where
  green := GreenBasicAll_holds
  transient := GridTransient_holds
  bits _ _ := BitLawsStationary_holds _
  meas _ _ _ := AllMeasurable_holds _
  least _ _ _ _ := LeastExists_holds _ _
  popStops _ _ _ := PopStops_holds _
  popLaw _ _ _ _ := PopLaw_holds _ _
  terminal _ _ _ _ := TerminalLawSourceFree_holds _ _
    (ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds _ _) (AllMeasurable_holds _))
    (AllMeasurable_holds _)

theorem s1Pieces : S1Pieces where
  a := S1a_holds GridNetWalk_holds
  f := S1f_holds
  b1 ha hf := S1b1_holds ha hf InverseEstimate_holds GreenBasicAll_holds GridTransient_holds
  b2 hf := S1b2_holds hf (fun _ _ _ => PopTail_holds _) GreenBasicAll_holds GridTransient_holds
  b3 ha h1 h2 := S1b3_holds ha h1 h2 s1Rows.popLaw (fun _ _ _ => PopCompare_holds _) s1Rows.least
    s1Rows.terminal GridTransient_holds s1Rows.meas s1Rows.popStops
  c1 := S1c1_holds (fun _ _ _ => LeastRestrict_holds _) fun _ _ _ => LeastMonotone_holds _
  c2 := S1c2_holds (fun _ _ _ _ _ _ _ => RestrictLaw_holds)
    (fun _ _ _ _ _ _ _ => RestrictIndep_holds) fun _ _ _ => BitLawsStationary_holds _
  d1 ha h1 h2 := S1d1_holds ha h1 h2 s1Rows.popLaw GridTransient_holds s1Rows.meas
  d2 ha := S1d2_holds ha (fun _ _ _ => PopCompare_holds _) fun _ _ _ => LeastMonotone_holds _
  e ha := S1e_holds ha (fun _ _ _ _ => MeanJumps_holds) s1Rows.popLaw s1Rows.least
    (fun _ _ _ => LeastMonotone_holds _) GridTransient_holds s1Rows.meas

theorem TestARW_holds : TestARW :=
  testARW_of_pieces s1Rows s1Pieces

theorem TestSSM_holds : TestSSM :=
  testSSM_of_pieces s1Rows s1Pieces

end ArwStacks
