/-
The potential of the Poisson input, compactness of the rescaled odometers and the limit equation, on
the line.
-/
import SpreadLine.Pieces
import ArwStacks.GreenBasic
import ArwStacks.HarmDiff
import ArwStacks.Restriction
import ArwPoint.PoissonPot
import ArwPoint.DiscreteMax
import ArwPoint.AsymArzela
import ArwPoint.InterpProps
import ArwPoint.LimitBounds
import ArwPoint.OscInterior
import ArwPoint.NearOutside
import ArwPoint.Equicont
import ArwPoint.CompactAsm
import ArwPoint.TestSet
import ArwPoint.FacesOutside
import ArwPoint.StepApprox
import ArwPoint.WeakDir
import ArwPoint.LapByParts
import ArwPoint.PotByParts
import ArwPoint.RiemannSum
import ArwPoint.TaylorLap
import ArwPoint.SupportInside
import ArwPoint.CubeRiemann
import ArwPoint.DistPde
import ArwPoint.CutLap
import ArwPoint.SecondDeriv
import ArwPoint.LevelSet
import ArwPoint.ZeroSet
import ArwPoint.PdeAsm

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SpreadLine

/-- **L6a.** The potential of the Poisson input. -/
theorem PoissonPotAll_holds : PoissonPotAll := PoissonPot_holds GreenBasic_holds

/-- **L6b.** Compactness. -/
theorem CompactPiece_holds : CompactPiece := fun h =>
  CompactAsm_holds InterpProps_holds LimitBounds_holds
    (Equicont_holds (OscInterior_holds h GreenBasic_holds HarmDiff_holds Restriction_holds)
      (NearOutside_holds h GreenBasic_holds Restriction_holds DiscreteMax_holds))
    AsymArzela_holds

/-- **L6c.** The limit equation. -/
theorem PdePiece_holds : PdePiece := fun h =>
  PdeAsm_holds InterpProps_holds LimitBounds_holds TestSet_holds FacesOutside_holds
    (WeakDir_holds InterpProps_holds StepApprox_holds)
    (DistPde_holds InterpProps_holds LapByParts_holds PotByParts_holds RiemannSum_holds
      TaylorLap_holds SupportInside_holds CubeRiemann_holds)
    h (ZeroSet_holds CutLap_holds SecondDeriv_holds LevelSet_holds)

end SpreadLine
