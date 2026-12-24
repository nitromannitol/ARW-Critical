/-
When `2 L < H` all lost pairs of a deferred jump are far: if the visit would be new, the first
vertex at the site of the jump is more than `H` from the new vertex in the tree.
-/
import LongRange.Forest.GoodFactsPiece

namespace ArwLongrange.Forest

open ArwLongrange

theorem SplitPiece_holds : SplitPiece := by
  intro G _ _ _ H L E m T x b P hH hL _ hb hP hm hG hT hB
  have hterm : ∀ z, 0 ≤ 2 * b * P (posOf T (m / 2) + x - posOf T z) ^ 3 := fun z => by
    have := hP (posOf T (m / 2) + x - posOf T z); positivity
  unfold lostPairs farPay
  split_ifs with hnone
  swap
  · exact Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact hterm z
      · exact le_rfl
  refine Finset.sum_le_sum fun z hz => ?_
  have hzL := (Finset.mem_filter.1 hz).2
  have hfar : Far E L m T (posOf T (m / 2) + x) z := by
    rcases hB with hE | ⟨j, hj, hjp, hjx, -⟩
    · exact Or.inl hE
    right
    obtain ⟨f, hfj, hfp, hfx, hfn, -, -⟩ := exists_first hG hj hjp
    have hu : ¬ Under (max 1 (m / 2 ^ H)) f := by
      intro h
      unfold lastBitBack at hnone
      rw [Option.map_eq_none_iff, List.find?_eq_none] at hnone
      exact hnone f (List.mem_reverse.2 (List.mem_range.2 (by omega)))
        (decide_eq_true ⟨hfp, hfx.trans hjx, h⟩)
    have h1 := lt_vdist_of_not_under (show 1 ≤ m by omega) hfp.1 hu
    refine ⟨f, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hfp, hfn⟩, hfx.trans hjx, ?_⟩
    have h2 := vdist_triangle m z f
    rw [vdist_comm f z]
    omega
  rw [ite_eq_left hfar]

end ArwLongrange.Forest
