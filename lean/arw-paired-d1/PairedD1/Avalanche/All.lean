/-
`th:q`. No hypothesis.
-/
import PairedD1.Avalanche.Assembly
import PairedD1.FullWindows.Assembly
import PairedD1.Parity.All
import PairedD1.Chain.All
import PairedD1.Chain.BlockProduct
import PairedD1.Chain.AllStationary
import PairedD1.Avalanche.ArriveFresh
import PairedD1.Avalanche.ArtificialStep
import PairedD1.Avalanche.AvalancheBasics
import PairedD1.Avalanche.Back
import PairedD1.Avalanche.Bad
import PairedD1.Avalanche.Early
import PairedD1.Avalanche.End
import PairedD1.Avalanche.Exception
import PairedD1.Avalanche.Frequency
import PairedD1.Avalanche.Many

namespace ArwPaired

theorem thQ_closed : ThQ := by
  obtain ⟨_, _, _, _, _, fair, _, _, prod, _⟩ := partA_closed
  exact thQ_of AvalancheBasics_holds walkFresh_holds ArtificialStep_holds ExceptionPiece_holds
    BackPiece_holds ManyPiece_holds EarlyPiece_holds FrequencyPiece_holds BadPiece_holds
    EndPiece_holds ArriveFresh_holds parityComparison_closed prod fair fullExp_holds

end ArwPaired

#print axioms ArwPaired.thQ_closed
