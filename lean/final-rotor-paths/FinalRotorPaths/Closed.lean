/-
The boundary paths of final rotors: all steps put together. The proposition with its three sentences, for every number of
particles and without hypotheses.
-/
import FinalRotorPaths.CardinalChords
import FinalRotorPaths.CardinalClosing
import FinalRotorPaths.CardinalComparison
import FinalRotorPaths.CardinalConvex
import FinalRotorPaths.CardinalCorner
import FinalRotorPaths.CardinalFired
import FinalRotorPaths.CardinalFlowFacts
import FinalRotorPaths.CardinalGrowth
import FinalRotorPaths.CardinalInterlace
import FinalRotorPaths.CardinalIntervals
import FinalRotorPaths.CardinalMain
import FinalRotorPaths.CardinalNoCircuit
import FinalRotorPaths.CardinalStop
import FinalRotorPaths.CardinalTops
import FinalRotorPaths.CardinalWinding
import FinalRotorPaths.PathsAcyclic
import FinalRotorPaths.PathsDiagonal
import FinalRotorPaths.PathsInterval
import FinalRotorPaths.PathsSecondFlow

set_option autoImplicit false

namespace FinalRotors

/-- **The boundary paths of final rotors**, for every `n`. Every site of the aggregate whose four neighbours are occupied
has fired; every exceptional site is joined, inside the exceptional set and by steps of length at most `√2`, to a site of
the aggregate with a nearest neighbour outside it; and from an exceptional site with four occupied neighbours one gets
there along the second flow, backwards, with at most one switch to the first flow. -/
theorem finalRotorCardinal_holds : finalRotorCardinal := by
  have t2 : rowT2 := rowT2_of rowT1_holds
  have t3 : rowT3 := rowT3_of rowT1_holds
  have g2 : rowG2 := rowG2_of (rowG1_of rowG0_holds)
  have c1 : rowC1 := rowC1_of (rowC1a_of t2 rowC0_holds) rowS0_holds g2
  have c2 : rowC2 := rowC2_of t3
  have f3 : rowF3 := rowF3_of (rowF1_of c1) (rowF2_of rowS0_holds g2 c1 t2) c1
  have f4 : rowF4 := rowF4_of g2 f3 rowC0_holds c2 rowC3_holds rowC4_holds
  have c5 : rowC5 := rowC5_of c1 g2 rowC0_holds c2 rowC3_holds rowC4_holds
  have h1 : rowH1 := rowH1_of rowL1_holds
  have k1 : rowK1 := rowK1_of c1 f3 f4 g2
  have k3 : rowK3 := rowK3_of k1 (rowE1_of c1) h1 rowL1_holds
  have k4 : rowK4 := rowK4_of f4 rowL1_holds k3 rowK4a_holds
  have k6 : rowK6 := rowK6_of rowP1_holds (rowK2_of rowL1_holds h1) c5
  exact rowK8s_of k1 k3 (rowK5s_of k3 k4) (rowK7s_of k1 k3 rowP3_holds k6) (SecondFlow.rowP5_of_rowP4 rowP4_holds) f4

/-- The second sentence alone: every exceptional site is joined inside the exceptional set to the boundary of the
aggregate, for every `n`. -/
theorem finalRotorBoundaryPaths_holds : finalRotorBoundaryPaths := finalRotorCardinal_holds.1

end FinalRotors

#print axioms FinalRotors.finalRotorCardinal_holds
#print axioms FinalRotors.finalRotorBoundaryPaths_holds
