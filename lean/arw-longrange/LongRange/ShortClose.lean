/-
`BelowOneStatement`: `ShortRoot` applied to the proofs of all its pieces.
-/
import LongRange.ShortRoot
import LongRange.ArrivalPiece
import LongRange.BoxesCountPiece
import LongRange.BoxesPiece
import LongRange.ConfineOnePiece
import LongRange.ConfineUpPiece
import LongRange.EndPiece
import LongRange.EntrancePiece
import LongRange.EnvPiece
import LongRange.GrowthPiece
import LongRange.HitPiece
import LongRange.LandPiece
import LongRange.LevelOneCountPiece
import LongRange.LocalOnePiece
import LongRange.LocalUpPiece
import LongRange.PotentialPiece
import LongRange.RunOnePiece
import LongRange.RunUpPiece
import LongRange.SmallPiece
import LongRange.SplitPiece
import LongRange.SurvivePiece
import LongRange.TrialMeasurablePiece
import LongRange.WalkMassPiece
import LongRange.WalkTailPiece

namespace ArwLongrange
namespace Short

theorem belowOne_of_two (hmass : WalkMassPiece) (htail : WalkTailPiece) : BelowOneStatement :=
  belowOne_of_shortPieces hmass htail
    SmallPiece_holds SplitPiece_holds EnvPiece_holds LandPiece_holds EntrancePiece_holds
    GrowthPiece_holds PotentialPiece_holds TrialMeasurablePiece_holds
    ConfineOnePiece_holds ConfineUpPiece_holds LocalOnePiece_holds LocalUpPiece_holds
    SurvivePiece_holds
    LevelOneCountPiece_holds BoxesPiece_holds BoxesCountPiece_holds
    ArrivalPiece_holds HitPiece_holds RunOnePiece_holds RunUpPiece_holds EndPiece_holds

/-- For small enough exponents the threshold is less than one, and some density below one has
survival. -/
theorem BelowOne_holds : BelowOneStatement :=
  belowOne_of_two WalkMassPiece_holds WalkTailPiece_holds

end Short
end ArwLongrange

#print axioms ArwLongrange.Short.BelowOne_holds
