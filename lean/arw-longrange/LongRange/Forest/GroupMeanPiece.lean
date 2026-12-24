/-
`GroupMeanPiece` (line 283, updates with truncated history): the visits of depth `H` below a vertex,
in the whole tree with lookback `H`, are the step of the mean operator on its state.
-/
import LongRange.StageBForest
import LongRange.Tree.Visits

namespace ArwLongrange.Forest

open TreeVisits

/-- **A group of visits is one step of `M`.** -/
theorem GroupMeanPiece_holds : GroupMeanPiece := by
  intro G _ _ _ P s r p H i T V h1 hpres hblank
  have hi : 1 ≤ i := hpres.1
  have htree : subtree i T = (TreeVisits.stateAt (G := G) H i T).tree := by
    funext u
    unfold TState.tree
    split_ifs with hu
    · rfl
    · have h21 : 1 < 2 ^ H := Nat.one_lt_two_pow (by omega)
      have hk : H ≤ Nat.log2 u := (Nat.le_log2 (by omega)).2 (Nat.le_of_not_lt hu)
      rw [subtree_two _ _ (by omega)]
      exact hblank _ ((Nat.mul_le_mul_left i (Nat.pow_le_pow_right (by omega) hk)).trans
        (mul_le_sub hi (by omega)))
  have hl : ∀ m ∈ List.range' (2 ^ H) (2 ^ H), 2 ^ H ≤ m ∧ m < 2 ^ (H + 1) := by
    intro m hm
    rw [List.mem_range'_1] at hm
    rw [pow_succ]
    omega
  have hg : (fun T' : ℕ → TCell G => ∑ j : Fin 2,
      if (j : ℕ) < ((T' i).kids : ℕ) then V (stateAt H T' (2 * i + j)) else 0)
      = fun T' => childSum H V (subtree i T') := by
    funext T'
    unfold childSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [childState_subtree hi, subtree_root]
    rfl
  rw [hg, visitsBack_eq, ← map_sub_range' hi, visitsW_sub hi _ _ hl h1 T hpres, meanOp_eq, htree]
  rfl

end ArwLongrange.Forest
