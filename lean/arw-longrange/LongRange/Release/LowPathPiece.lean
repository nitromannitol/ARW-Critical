/-
Along a path, the flag of the held site times the centred bit of the released one is nonnegative
unless the release visits one of the two (lines 305-313 of the text).
-/
import LongRange.StageBReleasePair
import LongRange.Release.TreeNoHitPiece

set_option autoImplicit false

namespace ArwLongrange.StageB.Release

theorem LowPathPiece_holds : LowPathPiece := by
  intro hR V _ _ s p r D hs hp hr hrs X v i hvi x
  split_ifs with h
  · exact neg_le_of_abs_le ((hR V s p r D {v} {v} {i} X i hs hp hr).1 x)
  · rw [not_or] at h
    rw [TreeNoHitPiece_holds V s p r D {v} {v} {i} X i (by simpa using hvi.symm) (by simpa using h),
      Finset.prod_singleton, ite_eq_left (Finset.mem_singleton_self i), Finset.erase_singleton,
      Finset.prod_empty, mul_one, neg_zero]
    exact mul_nonneg (by split_ifs <;> norm_num) (sub_nonneg.2 hrs)

end ArwLongrange.StageB.Release
