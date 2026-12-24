/-
`StrongLinkPiece` (line 294): the parts of `StageBStrong`, each with its proof.
-/
import LongRange.Forest.GoodFactsPiece
import LongRange.Forest.LinkPiece
import LongRange.Forest.MarkovPiece
import LongRange.Ident.DepthTreeBound
import LongRange.Ident.FirstCountPiece
import LongRange.Ident.KeepMeanPiece
import LongRange.Ident.KeptReadPiece
import LongRange.Ident.StrongAsmPiece
import LongRange.Ident.VisitCountBound
import LongRange.Model.MeasurablePiece
import LongRange.Model.RunPiece
import LongRange.Model.TorusLawPiece

namespace ArwLongrange
namespace StageB

open Forest

theorem StrongLinkPiece_holds : StrongLinkPiece :=
  have hTodo : LinkTodoBound := LinkTodoPiece_holds GoodFactsPiece_holds LinkGoodPiece_holds
  strongLinkPiece_of_parts GoodFactsPiece_holds RunPiece_holds TorusLawPiece_holds
    ArwLongrange.MeasurablePiece_holds (LinkPiece_holds GoodFactsPiece_holds) MarkovPiece_holds
    Forest.MeasurablePiece_holds LinkGoodPiece_holds NewVertexPiece_holds hTodo
    (LinkLegalPiece_holds RunPiece_holds LinkGoodPiece_holds hTodo) LinkSinksPiece_holds
    DepthTreeBound_holds VisitCountBound_holds FirstCountPiece_holds KeptReadPiece_holds
    KeepMeanPiece_holds StrongAsmPiece_holds

end StageB
end ArwLongrange
