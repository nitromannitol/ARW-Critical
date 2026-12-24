/-
The rows `Interp1Piece` and `Interp2Piece` (o.336-343), assembled from the cut `Cuts/Interp`.
-/
import HighDimSeeded.Lower.Proofs.Cube
import HighDimSeeded.Lower.Proofs.FreshHeld
import HighDimSeeded.Lower.Proofs.HeldInterp
import HighDimSeeded.Lower.Proofs.HeldState
import HighDimSeeded.Lower.Proofs.MeasRel
import HighDimSeeded.Lower.Proofs.Shift

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

theorem Interp1Piece_holds : Interp1Piece :=
  interp1Piece_of_cut ShiftStmt_holds MeasRelStmt_holds HeldStateStmt_holds FreshHeldStmt_holds
    CubeStmt_holds HeldInterpStmt_holds

theorem Interp2Piece_holds : Interp2Piece :=
  interp2Piece_of_cut ShiftStmt_holds MeasRelStmt_holds HeldStateStmt_holds FreshHeldStmt_holds
    CubeStmt_holds HeldInterpStmt_holds

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.Interp1Piece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.Interp2Piece_holds
