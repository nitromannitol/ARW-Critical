/-
The radial gap of point-source activated random walk: `PointSourceGapStatement` of `Statements.lean`, from the
root of `Root.lean` and the proofs of its pieces.
-/
import ArwExcursions.LeastAction
import ArwExcursions.Rate
import ArwExcursions.Run
import ArwExcursions.RunLink
import ArwExcursions.Shell
import ArwExcursions.Stabilizes
import ArwExcursions.GeometryFill
import ArwExcursions.GeometryVolume
import ArwExcursions.GeometryInner
import ArwExcursions.Final

namespace ArwExcursions

/-- Theorem `main`. -/
theorem pointSourceGap_holds : PointSourceGapStatement :=
  pointSourceGap_of_pieces run_holds runLink_holds leastAction_holds rateRoot_holds rateLipschitz_holds
    stabilizes_holds shell_holds (geometryPiece_of_points fill_holds volume_holds inner_holds) rateFacts_holds
    fewVisits_holds deterministic_holds

end ArwExcursions

#print axioms ArwExcursions.pointSourceGap_holds
