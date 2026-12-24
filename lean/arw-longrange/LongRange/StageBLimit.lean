/-
The end of the argument for the mean range and the transfer to the threshold (lines 305-313): the
two main statements of this part. The identity (lines 294-303) enters through `IdentBound`.
Definitions and statements only. The finer steps are in `StageBLimitPieces`.

Line numbers are those of the text. `r_h` is `rCrit d lam α h`, `ε` is `eps d α`.
-/
import LongRange.StageBFaces
import LongRange.StageBModelPieces

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-! ## Premises -/

/-- The statements on the model and the walk which the limits use. The first group are premises of the others. -/
def ModelFacts : Prop :=
  RunPiece ∧ ComparisonPiece ∧ ExtendPiece ∧ MonotonePiece ∧ MeasurablePiece ∧ BridgePiece ∧
    WalkMassPiece ∧ TorusLawPiece

/-- The statements on the model and the walk which this part uses. -/
def ModelEnds : Prop :=
  ModelFacts ∧ TorusDominatePiece ∧ KeepLimitPiece ∧ ExhaustPiece ∧ WalkTorusPiece ∧
    WalkBoundPiece

/-! ## The main statements -/

/-- **`eq:sus` and `eq:loc`** (lines 305-311), from the end statements of the other parts. The survival below one is a separate theorem, `BelowOne_holds`. -/
def LimitsEnd : Prop :=
  ModelEnds → TreeEnds → FirstReleaseEnd → IdentBound → BelowOneStatement →
    SusceptibilityStatement ∧ LocalizationStatement

/-- **The transfer to `ρ_⋆`** (lines 303 and 313): second order and all orders from `r_h`, and the
second theorem. -/
def TransferEnd : Prop :=
  ModelEnds → TreeEnds → IdentBound → LocalizationStatement →
    SecondOrderStatement ∧ AllOrdersStatement ∧ ScaleStatement

end StageB
end ArwLongrange
