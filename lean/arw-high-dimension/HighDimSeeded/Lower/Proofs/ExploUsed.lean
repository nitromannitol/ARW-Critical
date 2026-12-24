/-
In the exploration the boundary sites are unused and only used sites are toppled.
-/
import HighDimSeeded.Lower.Proofs.Shared.ExploInv

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

theorem ExploUsedStmt_holds : ExploUsedStmt := by
  intro d n H κ α k E
  have I := exploInv_run κ H α k
  exact ⟨I.bdry_unused, I.cnt_used⟩

end ArwHighDim.Seeded.Lower.LowerCut
