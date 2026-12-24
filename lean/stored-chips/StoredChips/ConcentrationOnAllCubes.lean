import StoredChips.ThermoMany
import StoredChips.ThermoOne
import StoredChips.ThermoAmplify
import StoredChips.ThermoRoot
import StoredChips.Claims.Decoupling
import StoredChips.Claims.DeletionAndGridBound
import StoredChips.Claims.PotentialApproximation
import StoredChips.Claims.ConcentrationOnAllCubes
import StoredChips.Claims.RestrictionAndIndependence
import ArwStacks.Detect

/-!
For independent copies of one stationary law at the sites, smallness of the potential along one sequence
of cubes gives concentration of the mean height on all large cubes. Takes the decoupling lemma (`SC0a`),
the bound on a large cube from separated cubes (second part of `SC0b`), the net of potentials (`SC1`)
and the invariance under translations (`SC4`).
-/

namespace HeightStacks

/-- Proof of `SC3`. -/
theorem SC3_holds (h0a : SC0a) (h0b : SC0b) (h1 : SC1) (h4 : SC4) : SC3 := by
  intro Ht _ _ _ _ κ hκ hB d _
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hMoved : Moved κ := ((h4 Ht).2 κ hκ).2.2.2.2.2
  exact Th.thermo_of hκ hB d hd (h0a Ht κ hκ hB d) hMoved
    (Th.Amplify_of hB (h1 Ht hB).2 ArwStacks.Detect_holds hMoved
      (Th.OneConfig_of hB Th.Many_holds)) h0b.2

#print axioms SC3_holds

end HeightStacks
