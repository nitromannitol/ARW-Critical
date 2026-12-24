/-
Summation by parts for the potential of a finite set against a function which vanishes off the set.
-/
import ArwPoint.PiecesB
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity ArwStacks Matrix

namespace ArwPoint

theorem PotByParts_holds : PotByParts := by
  intro d _ V v g hg
  have hadj : ∀ x y : Site d, Adj x y ↔ Adj y x := fun x y => by
    unfold Adj
    rw [Finset.sum_congr rfl fun k _ => show (x k - y k).natAbs = (y k - x k).natAbs by omega]
  have hsym : ∀ i j : V, walk d V i j = walk d V j i := fun i j => by
    simp only [walk, Matrix.of_apply, hadj (i : Site d) j]
  have hswap : ∑ i : V, (walk d V *ᵥ pot d V v) i * g i
      = ∑ j : V, pot d V v j * nbrAvg g j := by
    have h : ∀ j : V, nbrAvg g j = ∑ i : V, walk d V j i * g i := fun j =>
      (Restrict.walk_mulVec V g hg j).symm
    simp only [h, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i j]
    ring
  calc ∑ x : V, v x * g x
      = ∑ x : V, (pot d V v x * g x - (walk d V *ᵥ pot d V v) x * g x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← sub_mul, Restrict.pot_eq]
    _ = ∑ x : V, pot d V v x * lapR g x := by
        rw [Finset.sum_sub_distrib, hswap, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [lapR, mul_sub]

end ArwPoint
