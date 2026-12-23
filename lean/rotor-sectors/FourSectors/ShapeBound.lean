import FourSectors.Statements

/-!
The shape bound with an error `C log r`: a corollary of constant-distance circularity.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

theorem ShapeLog_holds : ShapeLog := by
  obtain ⟨C, hC⟩ := alignedCircularity_holds
  refine ⟨|C| + 1, 3, by positivity, by norm_num, fun G hG => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hC G.n G.one_le G.r rfl).2 G.A G.v G.isAgg
  have hlog : 1 ≤ Real.log G.r := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hle : C ≤ (|C| + 1) * Real.log G.r := by
    nlinarith [le_abs_self C, abs_nonneg C]
  constructor
  · intro x hx
    refine h2 (h1 ?_)
    simp only [zdBall, Set.mem_setOf_eq] at hx ⊢
    linarith
  · intro x hx
    have := h3 hx
    simp only [zdBall, Set.mem_setOf_eq] at this ⊢
    linarith

end AlignedRotor.FourSectors
