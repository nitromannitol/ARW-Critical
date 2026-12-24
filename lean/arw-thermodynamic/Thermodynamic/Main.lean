/-
The density theorem for activated random walk on a cube, in dimension at least two.
-/
import Thermodynamic.StatWired
import Thermodynamic.RhoIdent

namespace ArwThermodynamic

theorem densityTheorem : DensityTheorem :=
  densityTheorem_of_pieces StatWired_holds RhoIdent_holds

end ArwThermodynamic
