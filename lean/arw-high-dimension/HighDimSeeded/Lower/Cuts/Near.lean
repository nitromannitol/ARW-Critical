/-
Cut of the row `NearPiece` (o.76-86 and the second paper, p.71-81), the laws at the true
threshold.
  `NearTransferPiece`   `c:cons` (i) and (ii): from the scales around `r_h` to those around
                        `ρ_⋆`, since `ρ_⋆ - r_h` is below every scale in use
  `NearThresholdPiece`  the laws at `ρ_⋆` itself and `c:critical`
`nearPiece_of_cut` proves `NearPiece`.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- o.509-510: localization to order `q > k` moves the survival and tail laws from `r_h` to
`ρ_⋆`. -/
def NearTransferPiece : Prop :=
  LocalizationStatement → SurvivalStatement → TailStatement →
    NearSurvivalStatement ∧ NearTailStatement

/-- o.82-86: `θ(ρ_⋆)` by monotonicity, the tails at `ρ_⋆` as the case `a = 0`, `x = 1` of (ii). -/
def NearThresholdPiece : Prop :=
  ThetaMonoStmt → NearSurvivalStatement → NearTailStatement →
    AtThresholdStatement ∧ CorCriticalStatement

theorem nearPiece_of_cut (transfer : NearTransferPiece) (threshold : NearThresholdPiece) :
    NearPiece := by
  intro loc surv tail mono
  obtain ⟨hs, ht⟩ := transfer loc surv tail
  obtain ⟨ha, hc⟩ := threshold mono hs ht
  exact ⟨hs, ht, ha, hc⟩

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.nearPiece_of_cut
