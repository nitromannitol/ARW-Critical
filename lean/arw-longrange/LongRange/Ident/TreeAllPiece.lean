/-
`TreeAllPiece` (line 294): the expected number of vertices at depth `j` of the tree with all
visits is `ν M ^ j 1`.
-/
import LongRange.StageBIdent
import LongRange.Tree.TreeStatePiece

namespace ArwLongrange.StageB

open ArwLongrange ArwLongrange.TreeVisits

theorem TreeAllPiece_holds : TreeAllPiece := by
  intro G _ _ P δ hP 𝕜 _ s r p h h1 j
  have h2 : 2 ≤ 2 ^ h := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h1
  have hsum : depthSum h j (fun _ => (1 : 𝕜))
      = fun T : ℕ → TCell G => (depthCount j T : 𝕜) := by
    funext T
    unfold depthSum depthCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hc : ∀ T T' : ℕ → TCell G, (∀ u < 2 ^ (j + 1), T u = T' u) →
      (depthCount j T : 𝕜) = depthCount j T' := fun T T' e => by
    rw [depthCount_congr fun u hu => e u (hu.trans (Nat.pow_lt_pow_right (by omega) (by omega)))]
  rw [nu_iterate hP.1 hP.2.1 h1 j _ (⟨1, fun _ => norm_one.le⟩ : IsBdd fun _ => (1 : 𝕜))]
  unfold depthMean
  congr 1
  funext a _
  congr 1
  funext b k
  change _ = visitsBack P s r p h (List.range' 2 (2 ^ (j + 1) - 2))
    (fun T => (depthCount j T : 𝕜)) (rootTree b k)
  rw [visitsBack_eq, hsum,
    visitsW_drop hP.2.1 (n := j + 1) (by omega) (by omega : j + 1 ≤ h + j) hc]

end ArwLongrange.StageB
