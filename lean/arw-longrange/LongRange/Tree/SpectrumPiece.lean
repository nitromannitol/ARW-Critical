/-
`SpectrumPiece` (line 132 of the text): `SpectrumAsmPiece` applied to the column, the row, the
bound for the rest and the two rank identities.
-/
import LongRange.Tree.SpectrumAsmPiece
import LongRange.Tree.ColumnPiece
import LongRange.Tree.RowPiece
import LongRange.Tree.RestPiece
import LongRange.Tree.RankAsmPiece
import LongRange.Tree.RankPowerPiece
import LongRange.Tree.RankMeanPiece

namespace ArwLongrange
namespace StageB

theorem SpectrumPiece_holds : SpectrumPiece :=
  SpectrumAsmPiece_holds ColumnPiece_holds RowPiece_holds RestPiece_holds
    (RankAsmPiece_holds RankPowerPiece_holds RankMeanPiece_holds)

end StageB
end ArwLongrange
