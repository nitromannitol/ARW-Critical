module

public import DimRed.Later.PointClosed
public import DimRed.Later.RadUnbounded
public import DimRed.Later.LineSource

@[expose] public section

/-!
Rows closed with no open premise.
-/

namespace DimRed.Later

theorem radUnbounded_closed : RadUnbounded :=
  radUnbounded_holds pointSourceFinite_holds radFacts_closed

end DimRed.Later
