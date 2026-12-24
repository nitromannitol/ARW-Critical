/- Q10 (l.1931-1932): the map `Z ↦ Z^ω` is continuous on the dual. -/
import D4.Stage2.Proofs.Shared.DualField

open MeasureTheory
open LatticeProb.Sobolev Sandpile.Continuum

namespace D4

theorem Q10_proj_holds : Q10_proj := fun _ hs _U hU w =>
  ⟨omegaProj hs hU.2.1 hU.1.measurableSet w, isOmegaProj_omegaProj hs _ _ w⟩

end D4
#print axioms D4.Q10_proj_holds
