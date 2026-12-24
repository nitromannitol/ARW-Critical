/-
The summary statements of `Statements.lean`: the network part, its two bounds on jumps, the part on
the Green function, the common lemma for both models, and the first moment for both models.  Each
one is put together from the proofs of its statements, which lie in the files imported here.
-/
import ArwStacks.AllMeasurable
import ArwStacks.BNet
import ArwStacks.BitLawsStationary
import ArwStacks.ChainFromOnes
import ArwStacks.Cofactor
import ArwStacks.CountCocycle
import ArwStacks.DeleteSites
import ArwStacks.FirstAll
import ArwStacks.FreshDirections
import ArwStacks.GoodScaleAll
import ArwStacks.GreenFreeAll
import ArwStacks.GreenPointwiseAll
import ArwStacks.Heredity
import ArwStacks.InverseEquation
import ArwStacks.LeastExists
import ArwStacks.LeastMonotone
import ArwStacks.LeastRestrict
import ArwStacks.LeastSolves
import ArwStacks.MeanJumps
import ArwStacks.OrdinaryAction
import ArwStacks.OrdinaryTranslate
import ArwStacks.PopCompare
import ArwStacks.PopLaw
import ArwStacks.PopMeasurable
import ArwStacks.PopSelection
import ArwStacks.PopStops
import ArwStacks.PopTail
import ArwStacks.PopUnique
import ArwStacks.RestAll
import ArwStacks.RestrictIndep
import ArwStacks.RestrictLaw
import ArwStacks.RestrictStationary
import ArwStacks.RestrictTransient
import ArwStacks.Selection
import ArwStacks.SelectionProb
import ArwStacks.ShiftAction
import ArwStacks.ShiftBijection
import ArwStacks.ShiftsPreserve
import ArwStacks.TerminalLawARW
import ArwStacks.TerminalLawSourceFree
import ArwStacks.ThermoARWProof
import ArwStacks.ZeroBitTest

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwStacks

universe u v

theorem NetPart_holds {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)) : NetPart net ν := by
  have hM : AllMeasurable net := AllMeasurable_holds net
  have hC : CountCocycle.{v} := CountCocycle_holds
  have hP : ShiftsPreserve net ν := ShiftsPreserve_holds net ν
  have hA : ShiftAction net := ShiftAction_holds net hC
  have hB : ShiftBijection net ν := ShiftBijection_holds hC hP hM
  have hS : SelectionProb net ν := SelectionProb_holds
  exact ⟨hM, hC, hP, hA, LeastExists_holds net ν, LeastSolves_holds net, LeastMonotone_holds net,
    LeastRestrict_holds net, ZeroBitTest_holds net, hS, Heredity_holds, hB,
    InverseEquation_holds net ν, TerminalLawSourceFree_holds net ν hB hM,
    Selection_holds net ν hA, FreshDirections_holds net ν hS hM,
    ChainFromOnes_holds net, TerminalLawARW_holds net,
    ⟨PopStops_holds net, PopUnique_holds net, PopMeasurable_holds net, PopSelection_holds net ν,
      PopLaw_holds net ν, PopTail_holds net, PopCompare_holds net⟩,
    DeleteSites_holds, Cofactor_holds⟩

theorem PartB_holds : PartB.{u, v} :=
  ⟨fun _ _ _ _ _ _ _ => ⟨fun net ν => NetPart_holds net ν, BitLawsStationary_holds _, RestrictIndep_holds,
    RestrictTransient_holds, RestrictStationary_holds, RestrictLaw_holds⟩,
    InverseEstimate_holds⟩

theorem PartBTwo_holds : PartBTwo.{u, v} := fun _ _ _ _ _ _ _ _ _ =>
  ⟨MeanJumps_holds, OrdinaryAction_holds, OrdinaryTranslate_holds⟩

theorem PartC_holds : PartC :=
  ⟨GreenBasic_holds, GreenPointwise_holds, HarmDiff_holds, Restriction_holds, PotentialNet_holds,
    Detect_holds, DiagDist_holds, GreenFree_holds⟩

theorem PartT_holds : PartT.{u, v} :=
  ⟨GridNetWalk_holds, GridTransient_holds, StatRelabel_holds, StatProduct_holds,
    GridRestrict_holds, GridTranslate_holds, TestARW_holds, TestSSM_holds, ThermoARW_holds,
    ThermoSSM_holds⟩

theorem PartFirst_of (hGood : GoodScale) : PartFirst :=
  ⟨hGood, fun d _ hd => FirstARWAll_holds hGood PotentialNet_holds d (le_trans one_le_two hd),
    FirstSSM_holds hGood PotentialNet_holds⟩

/-- The first version, without a hypothesis. -/
theorem PartFirst_holds : PartFirst := PartFirst_of GoodScale_holds

/-- Activated random walk on a cube, without a hypothesis. -/
theorem FirstARWAll_proved : FirstARWAll :=
  FirstARWAll_holds GoodScale_holds PotentialNet_holds

theorem FirstARW_proved : FirstARW :=
  fun d _ hd => FirstARWAll_proved d (le_trans one_le_two hd)

/-- The sandpile on a cube, without a hypothesis. -/
theorem FirstSSM_proved : FirstSSM := FirstSSM_holds GoodScale_holds PotentialNet_holds

end ArwStacks
