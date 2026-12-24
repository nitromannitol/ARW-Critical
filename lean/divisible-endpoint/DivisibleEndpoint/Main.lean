/-
The endpoint `p = 3`: on an infinite connected graph of bounded degree, i.i.d. masses with mean
below one and a finite third moment of the positive part give a uniformly bounded expected
odometer and almost sure stabilization. The six pieces put into `DivisibleEndpoint.root`.
-/
import DivisibleEndpoint.Root
import DivisibleEndpoint.SixthMoment
import DivisibleEndpoint.WalkPowers
import DivisibleEndpoint.SceneryTail
import DivisibleEndpoint.TruncMoments
import DivisibleEndpoint.SeriesSum
import DivisibleEndpoint.CoreAssembly

namespace DivisibleEndpoint

universe u

/-- **Stabilization at `p = 3`.** -/
theorem stabilization_three : Goal.{u} :=
  root sixthMoment walkPowers_holds sceneryTail truncMoments_holds seriesSum_holds coreAssembly

end DivisibleEndpoint
