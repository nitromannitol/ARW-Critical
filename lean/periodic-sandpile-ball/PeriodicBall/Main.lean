import PeriodicBall.CrudeShell
import PeriodicBall.ExampleRow
import PeriodicBall.ExistsUnique
import PeriodicBall.GraphMinimum
import PeriodicBall.GraphRow
import PeriodicBall.GreenBounds
import PeriodicBall.GreenConv
import PeriodicBall.Hausdorff
import PeriodicBall.HubCells
import PeriodicBall.ImageBound
import PeriodicBall.InnerLog
import PeriodicBall.KilledGreenRow
import PeriodicBall.LeastAction
import PeriodicBall.LegalOrder
import PeriodicBall.LimitSetRow
import PeriodicBall.MinPrinciple
import PeriodicBall.OuterLog
import PeriodicBall.PartialCycles
import PeriodicBall.Profile
import PeriodicBall.Radial
import PeriodicBall.Redistribution
import PeriodicBall.Rule
import PeriodicBall.Simulation
import PeriodicBall.SmallN
import PeriodicBall.SummedDifferences
import PeriodicBall.Transfer

/-!
The rows of the plan put together: first the main theorem from the bound on the image term of the
killed Green function (row 22), together with the bound in cells, then both without a hypothesis.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

theorem both_of_row22 (h22 : Row22) : MainTheorem ∧ CellBounds := by
  have h7 := row07_holds
  have h8 := row08_holds
  have h9 := row09_holds
  have h11 := row11_holds
  have h18 := row18_holds
  have h21 := row21_holds
  have h1 := row01_of row06_holds h8
  have h3 := row03_of row02_holds row06_holds h18
  have h4 := row04_of h7
  have h10 := row10_of h9 h11
  have h12 := row12_of h1 h3 h8 h18
  have h13 := row13_of h8
  have h23 := row23_of h21 h22
  have h24 := row24_of h3 h8 h18 h21 h22 h23
  have h25 := row25_of h3 h8 h18 h21 h22 h23
  have h5 := row05_of h8 h12 h13 h24 h25
  have h14 := row14_of h8 h9 h10 h11 h12 h13 h24 h25
  have h15 := row15_of h4 h5 h7 h8 h9 h10 h11 (row19_of h7)
  have h20 := row20_of h7 h8 h9 h11 h15
  have h26 := row26_of h11
  exact ⟨mainTheorem_of_rows h7 h14 h15 row16_holds (row17_of h7) h20 h26 row27_holds,
    cellBounds_of_rows h14 h15 h20 h26⟩

/-- The example of the detector graphs, the graph, the finished sandpile, the ball limit with its
error, the limit set and the case `d = 2`. -/
theorem mainTheorem_holds : MainTheorem :=
  (both_of_row22 (row22_of row06_holds row18_holds row21_holds)).1

/-- The bound in cells, for every number of chips: with `R = (N / (D K ω_d))^(1/d)`, every vertex of
a cell at distance below `R - C log (2 + R)` from the source topples, and none beyond
`R + C log (2 + R)`. -/
theorem cellBounds_holds : CellBounds :=
  (both_of_row22 (row22_of row06_holds row18_holds row21_holds)).2

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.mainTheorem_holds
#print axioms LaplacianGrowth.PeriodicBall.cellBounds_holds
