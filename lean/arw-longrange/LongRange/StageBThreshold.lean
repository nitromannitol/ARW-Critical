import LongRange.StageBTreeEnds

/-!
# The long-range walk, second stage: the upper bound on the critical density

The one row that concludes `ThresholdUpper`. A statement only; nothing is proved here.
-/

namespace ArwLongrange
namespace StageB

/-- **`r_c ≤ r_h + ε^k` from survival above `r_h`.**

Text: lines 136 and 175. At `δ = ε^k` the survival bound gives `theta > 0` at `r_h + ε^k`; the
piece on `rCrit` puts this density in `[0, 1]` for small `α`. -/
def ThresholdUpperPiece : Prop :=
  SurvivalLower → CritPiece → ThresholdUpper

end StageB
end ArwLongrange
