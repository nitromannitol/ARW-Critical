/-
The incompressibility theorem and the four intermediate claims, from the theorems of `ArwStacks`
and the proved steps.
-/
import Incompressibility.Root
import Incompressibility.ModeLimit
import Incompressibility.SineBasis
import Incompressibility.SineEigen
import Incompressibility.PotBound
import Incompressibility.WeakLimit
import Incompressibility.BoxTail
import Incompressibility.ShellFacts
import Incompressibility.CornerCost
import Incompressibility.WiredStack
import Incompressibility.LimitFacts
import Incompressibility.BlockProduct
import Incompressibility.CubeDensity
import Incompressibility.CubeLower
import Incompressibility.PackBound
import Incompressibility.ManyDense
import Incompressibility.UpperLarge
import ArwStacks.BNet
import ArwStacks.TerminalLawARW
import ArwStacks.Cofactor
import ArwStacks.DiagDist
import ArwStacks.ThermoARWProof

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

theorem incompressibility_holds :
    Incompressibility ∧ BlockDomination ∧ ModeLimit ∧ WeakLimit ∧ BoxTail :=
  incompressibility_of_pieces GridNetWalk_holds
    (fun d _ V => TerminalLawARW_holds (gridNet d V)) ThermoARW_holds
    (Th.Delete_of StatRelabel_holds GridRestrict_holds) (Th.DetRatio_of GridRestrict_holds)
    Th.GridFacts_of GridTransient_holds (fun _ _ _ => Cofactor_holds) DiagDist_holds
    WiredStack_holds LimitFacts_holds BlockProduct_holds CubeDensity_holds ModeLimit_holds
    SineBasis_holds SineEigen_holds PotBound_holds WeakLimit_holds BoxTail_holds CubeLower_holds
    ShellFacts_holds CornerCost_holds PackBound_holds ManyDense_holds
    UpperLarge_holds

end ArwIncompressibility
