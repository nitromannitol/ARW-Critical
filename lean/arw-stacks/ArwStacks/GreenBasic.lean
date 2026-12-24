/-
`l:green_basic`: the three bounds put together.
-/
import ArwStacks.Green
import ArwStacks.GreenPot
import ArwStacks.GreenOrder
import ArwStacks.GreenDiag

open ArwMonotonicity ArwDensity

namespace ArwStacks

theorem GreenBasicAll_holds : GreenBasicAll := by
  intro d hd
  obtain ⟨C₀, h₀, hpot⟩ := GreenPot_holds d hd
  obtain ⟨C₁, h₁, hdiag⟩ := GreenDiag_holds d hd
  refine ⟨max C₀ C₁, lt_of_lt_of_le h₀ (le_max_left _ _), fun m hm z V hV => ⟨fun i => ?_,
    fun i j => ?_⟩⟩
  · exact (hpot m hm z V hV i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have h := GreenOrder_holds d (by omega) V i j
    exact ⟨h.1, h.2, (hdiag m hm z V hV j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (gBound_nonneg d hm))⟩

theorem GreenBasic_holds : GreenBasic := by
  intro d hd
  obtain ⟨C, hC, h⟩ := GreenBasicAll_holds d (le_trans one_le_two hd)
  refine ⟨C, hC, fun m hm z V hV => ?_⟩
  have h' := h m hm z V hV
  rwa [gBound_of_two_le hd] at h'

end ArwStacks
