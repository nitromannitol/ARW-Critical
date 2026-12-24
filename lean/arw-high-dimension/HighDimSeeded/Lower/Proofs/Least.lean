/-
`LeastPiece` (o.116-122 (i), (ii)): least action and order independence of the weak stabilization
on the torus with held sites, from the statements for general vertex sets.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.StabExists

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

theorem LeastPiece_holds : LeastPiece := by
  intro hW hS d n lam r p hd hlam hr hp α S
  filter_upwards [hS (Torus d n) d tstep lam r p hd hlam hr hp Set.univ ↑S α] with κ hκ
  obtain ⟨l, hl, hs⟩ := hκ
  obtain ⟨hmax, hhold, hvis⟩ := hW (Torus d n) d tstep Set.univ ↑S α κ l hl hs
  refine ⟨l, hl, hs, hhold, hmax, fun l' hl' hs' => ?_, fun x => ?_⟩
  · exact (hW (Torus d n) d tstep Set.univ ↑S α κ l' hl' hs').2.1.symm
  · exact (hvis x).trans (and_iff_right (Set.mem_univ x))

theorem LeastStmt_holds : LeastStmt := LeastPiece_holds LeastWStmt_holds StabExistsStmt_holds

end ArwHighDim.Seeded.Lower
