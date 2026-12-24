/-
The density of the limit where the odometer is positive, in every dimension `d ≥ 1`.
-/
import SpreadLine.Forms
import ArwPoint.InterpProps
import ArwPoint.SupportInside
import ArwPoint.EtaRho

namespace SpreadLine

/-- **L2.** Where the limit of the odometers is positive, the limit of the occupations is `ρ`. -/
theorem etaRhoAll_holds : EtaRhoAll :=
  ArwPoint.EtaRho_holds ArwPoint.InterpProps_holds ArwPoint.SupportInside_holds

end SpreadLine
