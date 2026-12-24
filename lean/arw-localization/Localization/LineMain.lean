/-
Theorem `t:main` of `localization.tex` for activated random walk in every dimension `d ≥ 1`, from the
theorem of `spread.tex` in every dimension `d ≥ 1`.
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
import Thermodynamic.Main

namespace ArwLocalization

/-- The localization piece of the line. -/
theorem localizationPiece_holds : SpreadLine.SpreadARWAll → SpreadLine.LocalizationAll :=
  fun spread =>
    localizationAll_of ArwThermodynamic.densityTheoremAll spread ConeFacts_holds
      AddCone_holds PoissonCone_holds Recursion_holds Loss_holds Visits_holds Balance_holds
      (Before_holds StackLaw_holds) TotalTail_holds After_holds Gain_holds Harmonic_holds
      Force_holds Hit_holds Decay_holds Derivative_holds Local_holds Variance_holds Clt_holds
      Positive_holds

end ArwLocalization
