/- The proof of `RCritExpansionStatement`. -/
import LongRange.RootExpansionStatement
import LongRange.StageBClosed
import LongRange.Ident.RootEnd
import LongRange.Ident.WindowPiece
import LongRange.Ident.TreeSecondPiece
import LongRange.Tree.TreeNewPiece
import LongRange.WalkMassPiece
import LongRange.Model.WalkBoundPiece

namespace ArwLongrange

open StageB

/-- The critical density of the branching process has an expansion in powers of `α` to every order,
is `s + O(ε)`, and is `s + s (1 - s) P^{*2}(0) + O(ε^3)` at depth at least four. -/
theorem rCrit_expansion : RCritExpansionStatement := by
  intro d hd lam hlam h hh
  refine ⟨RootSeries_holds d hd lam hlam h hh, ?_, fun h4 => ?_⟩
  · obtain ⟨α₀, C, hα₀, hC, H⟩ := CritPiece_holds d hd lam hlam h hh
    exact ⟨α₀, C, hα₀, hC, fun α hα => (H α hα).1⟩
  · obtain ⟨C, α₀, hC, hα₀, H⟩ := (RootEnd_holds AugEnd_holds AhEnd_holds TreeNewPiece_holds
      WindowPiece_holds TreeSecondPiece_holds WalkMassPiece_holds WalkBoundPiece_holds).1
      d hd lam hlam h h4
    exact ⟨α₀, C, hα₀, hC, H⟩

end ArwLongrange
