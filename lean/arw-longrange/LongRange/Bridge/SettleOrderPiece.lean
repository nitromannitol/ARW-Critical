/-
`SettleOrderPiece` (line 93 of the text): with threshold one, the stabilization `stabAt` is that
of the library.
-/
import LongRange.StageBBridgeParts
import LongRange.StepOne.VisHyp

open ArwMonotonicity

namespace ArwLongrange
namespace StageB

theorem SettleOrderPiece_holds : SettleOrderPiece :=
  fun _ _ _ N _ W f η => congrFun (StepOne.stabAt_one_eq N W f) η

end StageB
end ArwLongrange
