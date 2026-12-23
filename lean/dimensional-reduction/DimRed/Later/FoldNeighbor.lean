/-
The fold at the centre of the cube, from the invariance of the odometer under the
symmetries of the cube.
-/
module

public import DimRed.Later.Pieces
public import DimRed.Support.Symmetry

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem foldNeighbor_holds : FoldNeighbor := by
  intro d N c t x i hx
  have h := odo_cubeSym d N (fun _ => c) (fun _ _ _ => rfl) t (Equiv.refl _)
    (fun j => decide (j ≠ i)) (x - unit i)
  rw [← h]
  congr 1
  have hN : loCoord N + hiCoord N = if Even N then 1 else 2 := by
    unfold loCoord hiCoord sideHalf
    split_ifs with hN
    · rw [Nat.even_iff] at hN; omega
    · rw [Nat.even_iff] at hN; omega
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [cubeSym, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
      Equiv.refl_apply, hN]
    split_ifs <;> simp [unit, hx]
  · simp only [cubeSym, ne_eq, hj, not_false_eq_true, decide_true, ite_true, Equiv.refl_apply]
    split_ifs <;> simp [unit, hj]

end DimRed.Later
