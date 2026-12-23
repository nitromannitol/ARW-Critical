import FourSectors.Count
import FourSectors.Cycle
import FourSectors.Direction
import FourSectors.FineGradient
import FourSectors.LocalGradient
import FourSectors.Main
import FourSectors.Proportions
import FourSectors.RateLast
import FourSectors.Sign

/-!
The angular error and the limiting proportions of the four directions of first entry.
-/

namespace AlignedRotor.FourSectors

/-- The colour pattern along chains of sites, for all four directions. -/
theorem colourChain_holds : ColourChain :=
  colourChain_of fun s => by
    fin_cases s
    exacts [stepEast_holds, stepNorth_holds, stepWest_holds, stepSouth_holds]

/-- The gradient of the odometer up to a logarithmic error. -/
theorem fineGradient_holds : FineGradient :=
  fineGradient_of localGradient_holds ShapeLog_holds obstQ_holds kernelDiff_holds latticeSums_holds

/-- The comparison of the visits of `x` and `x - v` for every vector `v`, with a rate. -/
theorem directionRate_holds : DirectionRate :=
  directionRate_of fineGradient_holds (crossingPortion_of fineGradient_holds ShapeLog_holds cutLemma_holds)
    signLemma_holds cycleLemma_holds

/-- A site `z` whose direction of first entry is not that of its sector lies at an angle of order
`(log |z| / |z|) ^ (1 / 2)` from the boundary of the sector. -/
theorem rateTheorem_holds : RateTheorem :=
  rate_of ShapeLog_holds fineGradient_holds directionRate_holds entry_holds colourChain_holds

/-- The proportions of the four directions of first entry among the settled sites tend to 1/2, 1/8, 1/4, 1/8. -/
theorem limitingProportions_holds : LimitingProportions :=
  proportions_of sectorCount_holds theorem1_holds entry_holds ShapeLog_holds

/-- The four results on the direction of first entry. -/
theorem firstEntry_results : FirstEntryUnique ∧ Theorem1 ∧ RateTheorem ∧ LimitingProportions :=
  ⟨firstEntryUnique_holds, theorem1_holds, rateTheorem_holds, limitingProportions_holds⟩

end AlignedRotor.FourSectors
