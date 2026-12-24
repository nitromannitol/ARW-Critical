/-
The runs of `Statements.lean` are the runs of `Model.lean` with the threshold `1`.
-/
import LongRange.ModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange

theorem BridgePiece_holds : BridgePiece := by
  intro d η ins
  have hstep : ∀ (c : (Site d → Option ℕ) × (Site d → ℕ)) (x : Site d),
      topple ins c x
        = (move x (ofSteps ins x (c.2 x)) c.1, Function.update c.2 x (c.2 x + 1)) := by
    intro c x
    unfold topple ofSteps
    cases ins x (c.2 x) with
    | none => rfl
    | some y => rfl
  have hrun : ∀ l, run η ins l = mrun (ofSteps ins) η l := by
    intro l
    unfold run mrun
    congr 1
    funext c x
    exact hstep c x
  have hlegal : ∀ l, Legal η ins l ↔ TLegal (fun _ => 1) (ofSteps ins) η l := by
    intro l
    refine forall_congr' fun k => forall_congr' fun h => ?_
    rw [hrun, Nat.cast_one.symm, Nat.cast_le]
    exact Iff.rfl
  refine ⟨hrun, hlegal, fun l => ?_, ?_⟩
  · refine Finset.sum_congr rfl fun x _ => ?_
    unfold departures
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    simp [ofSteps]
  · unfold ArwLongrange.range visitedSites
    simp only [hrun, hlegal]

end ArwLongrange
