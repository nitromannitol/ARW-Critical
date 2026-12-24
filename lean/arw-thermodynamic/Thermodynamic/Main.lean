/-
The density theorem for activated random walk on a cube, in every dimension.
-/
import Thermodynamic.StatWired
import Thermodynamic.RhoIdent

namespace ArwThermodynamic

theorem densityTheoremAll : DensityTheoremAll :=
  densityTheoremAll_of_pieces StatWired_holds RhoIdent_holds

theorem densityTheorem : DensityTheorem :=
  densityTheorem_of_pieces StatWired_holds RhoIdent_holds

end ArwThermodynamic
