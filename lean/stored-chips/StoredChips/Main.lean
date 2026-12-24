import StoredChips.DensityFromClaims
import StoredChips.TwoSidedChain
import StoredChips.MarkovProperty
import StoredChips.SourceShift
import StoredChips.FreshAfterStabilization
import StoredChips.StackReading
import StoredChips.TerminalLawStationary
import StoredChips.UniqueStationaryLaw
import StoredChips.DensityLowerBound
import StoredChips.LeastSolutions
import StoredChips.ShiftsAndInverseEquation
import StoredChips.MeanIdentity
import StoredChips.Decoupling
import StoredChips.DeletionAndGridBound
import StoredChips.PotentialApproximation
import StoredChips.DensityAlongCubes
import StoredChips.ConcentrationOnAllCubes
import StoredChips.RestrictionAndIndependence

/-!
The density theorem (`StoredChips.DensityTheorem`), from `densityTheorem_of` and the proofs of its
hypotheses.
-/

namespace HeightStacks

/-- The density theorem. -/
theorem densityTheorem : StoredChips.DensityTheorem := by
  have h3a : P3a1 := P3a1_holds
  have h4m : T4a := T4a_holds
  have h4a : P4a := P4a_holds
  have h4b : P4b := P4b_holds h3a P3a2_holds h4m h4a
  have h5a : P5a := P5a_holds T1b_holds h3a
  have h5 : P5b := P5b_holds h4m h4a h4b h5a h3a
  have h4 : SC4 := SC4_holds h3a
  have h1 : SC1 := SC1_holds
  have h0b : SC0b := SC0b_holds h3a h4
  have h0a : SC0a := SC0a_holds T1b_holds h4m h4a T4b_holds h3a h4 h0b.1
  exact densityTheorem_of h3a h5 SP6_holds h4 (SC2_holds h0a h1 h4 h4m h4a h3a)
    (SC3_holds h0a h0b h1 h4) (SP7_holds h5)

end HeightStacks

#print axioms HeightStacks.densityTheorem
