/-
`SecondOrderPiece` (line 303): the second order of the survival threshold, from `eq:loc` at depth
`4` and the second order of the critical density.
-/
import LongRange.StageBLimitPieces

namespace ArwLongrange
namespace StageB

theorem SecondOrderPiece_holds : SecondOrderPiece := by
  intro hmass hroot hloc d hd lam hlam
  obtain ⟨-, c₀, C₀, hc₀, hcC, hm⟩ := hmass d hd
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  obtain ⟨CL, αL, hCL, hαL, hL⟩ := hloc d hd lam hlam 4 4 le_rfl le_rfl
  obtain ⟨CR, αR, hCR, hαR, hR⟩ := hroot d hd lam hlam 4 le_rfl
  refine ⟨CL + CR, min αL (min αR (min (1 / 4) (1 / C₀))), by positivity,
    lt_min hαL (lt_min hαR (lt_min (by norm_num) (by positivity))), fun α hα => ?_⟩
  have a1 : α ∈ Set.Ioc (0 : ℝ) αL := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  have a' := hα.2.trans (min_le_right _ _)
  have a2 : α ∈ Set.Ioc (0 : ℝ) αR := ⟨hα.1, a'.trans (min_le_left _ _)⟩
  have a'' := a'.trans (min_le_right _ _)
  have a3 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, a''.trans (min_le_left _ _)⟩
  have a4 : α ≤ 1 / C₀ := a''.trans (min_le_right _ _)
  obtain ⟨h1, h2, -⟩ := hm α a3
  have h0 : 0 ≤ eps d α := (mul_nonneg hc₀.le hα.1.le).trans h1
  have h4 : eps d α ≤ 1 := by
    refine h2.trans ?_
    rw [le_div_iff₀ hC₀] at a4
    linarith
  have e1 : |rhoStar d lam α - rCrit d lam α 4| ≤ CL * eps d α ^ 3 :=
    (hL α a1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h0 h4 (by norm_num)) hCL.le)
  rw [add_mul]
  exact (abs_sub_le _ (rCrit d lam α 4) _).trans (add_le_add e1 (hR α a2))

end StageB
end ArwLongrange
