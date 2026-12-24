/-
Theorem `t:main` of `localization.tex` for activated random walk: the root of
`Localization/Root.lean` with the proved statements filled in.

`localizationARW_holds` is `LocalizationARW` with no hypothesis. The density theorem is
`ArwThermodynamic.densityTheorem` and the theorem of `spread.tex` is `ArwSpread.spreadARW_holds`.
-/
import Localization.Root
import Localization.ConeFacts
import Localization.AddCone
import Localization.PoissonCone
import Localization.Recursion
import Localization.Loss
import Localization.Visits
import Localization.BalanceProof
import Localization.StackLawProof
import Localization.Before
import Localization.TotalTail
import Localization.After
import Localization.Gain
import Localization.Harmonic
import Localization.Force
import Localization.Hit
import Localization.Decay
import Localization.Derivative
import Localization.Local
import Localization.Variance
import Localization.Clt
import Localization.Positive
import Spread.Main
import Thermodynamic.Main

namespace ArwLocalization

/-- `t:main` for activated random walk. -/
theorem localizationARW_holds : LocalizationARW :=
  localizationARW_of ArwThermodynamic.densityTheorem ArwSpread.spreadARW_holds ConeFacts_holds
    AddCone_holds PoissonCone_holds Recursion_holds Loss_holds Visits_holds Balance_holds
    (Before_holds StackLaw_holds) TotalTail_holds After_holds Gain_holds Harmonic_holds
    Force_holds Hit_holds Decay_holds Derivative_holds Local_holds Variance_holds Clt_holds
    Positive_holds

end ArwLocalization
