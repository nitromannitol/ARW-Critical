/-
The rows of the point source whose premises are all proved.
-/
module

public import DimRed.Later.SourceMonotone
public import DimRed.Later.RadFacts
public import DimRed.Later.SigNonneg
public import DimRed.Later.LowBound
public import DimRed.Later.GapGrowth
public import DimRed.Later.GapPropagates
public import DimRed.Later.GapVanishes
public import DimRed.Later.SigInvariant
public import DimRed.Later.AxisHeight
public import DimRed.Later.AxisFormula
public import DimRed.Later.Growth

@[expose] public section

namespace DimRed.Later

theorem sourceMonotone_closed : SourceMonotone := sourceMonotone_holds
theorem radFacts_closed : RadFacts := radFacts_holds sourceMonotone_closed
theorem sigNonneg_closed : SigNonneg := sigNonneg_holds
theorem lowBound_closed : LowBound := lowBound_holds radFacts_closed sourceMonotone_closed
theorem gapGrowth_closed : GapGrowth := gapGrowth_holds radFacts_closed sourceMonotone_closed
theorem gapPropagates_closed : GapPropagates :=
  gapPropagates_holds radFacts_closed sourceMonotone_closed
theorem gapVanishes_closed : GapVanishes :=
  gapVanishes_holds gapPropagates_closed gapGrowth_closed radFacts_closed
theorem sigInvariant_closed : SigInvariant := sigInvariant_holds sourceMonotone_closed
theorem axisHeight_closed : AxisHeight := axisHeight_holds radFacts_closed sourceMonotone_closed
theorem axisFormula_closed : AxisFormula :=
  axisFormula_holds radFacts_closed lowBound_closed sourceMonotone_closed
theorem growth_closed : Growth := growth_holds sourceMonotone_closed radFacts_closed

end DimRed.Later
