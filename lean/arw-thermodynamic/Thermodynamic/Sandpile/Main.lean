/-
The density theorem for the stochastic sandpile in every dimension.
-/
import Thermodynamic.Sandpile.StatInvariant
import Thermodynamic.Sandpile.Unique

namespace ArwThermodynamic.Sandpile

theorem sandpileDensityTheorem : SandpileDensityTheorem :=
  sandpileDensityTheorem_of_pieces statInvariant_holds stationaryUnique_holds

end ArwThermodynamic.Sandpile
