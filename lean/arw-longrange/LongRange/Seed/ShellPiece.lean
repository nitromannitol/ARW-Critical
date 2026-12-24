/-
A step is omitted with probability `O(ε ^ b₀)` (line 163, shell summation): the omitted steps are
longer than `M / (100 L)`, the tail of the walk is `C ρ ^ (-α)`, and `ε ^ (-B α)` stays bounded.
-/
import LongRange.StageBSeedParts
import LongRange.StepLaw
import LongRange.WalkTailPiece

open MeasureTheory ArwMonotonicity

namespace ArwLongrange
namespace StageB

theorem ShellPiece_holds : ShellPiece := by
  intro hM d hd k _
  obtain ⟨_, c, C₁, hc, hcC, hw⟩ := hM d hd
  obtain ⟨_, CT, _, hCT, htail⟩ := Short.WalkTailPiece_holds hM d hd
  set B := seedB d k with hB
  set b : ℝ := ((4 * k + 10 : ℕ) : ℝ) with hb
  have hC₁ : 0 < C₁ := hc.trans_le hcC
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast (by omega : 1 ≤ 4 * k + 10)
  refine ⟨CT * (400 * Real.exp (B * (|Real.log c| + 1))),
    min (min (1 / 4) (1 / (2 * C₁))) (b / (B + 9)),
    mul_pos hCT (mul_pos (by norm_num) (Real.exp_pos _)),
    lt_min (lt_min (by norm_num) (by positivity)) (by positivity), fun α hα => ?_⟩
  have hα0 : 0 < α := hα.1
  have hα4 : α ≤ 1 / 4 := hα.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαC : α ≤ 1 / (2 * C₁) := hα.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαb : α ≤ b / (B + 9) := hα.2.trans (min_le_right _ _)
  obtain ⟨hεlo, hεhi, hP, hsum⟩ := hw α ⟨hα0, hα4⟩
  set ε := eps d α with hε
  have hε0 : 0 < ε := (mul_pos hc hα0).trans_le hεlo
  have hε2 : ε ≤ 1 / 2 := by
    refine hεhi.trans ?_
    rw [le_div_iff₀ (by positivity)] at hαC
    linarith
  have hlogε : Real.log ε ≤ -Real.log 2 := by
    rw [← Real.log_inv]
    exact Real.log_le_log hε0 (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the side of the box
  set x : ℝ := ε ^ (-b / α) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hε0 _
  have hlogx : Real.log x = -(b / α) * Real.log ε := by
    rw [hx, Real.log_rpow hε0, neg_div]
  have hbα : (B : ℝ) + 9 ≤ b / α := by
    rw [le_div_iff₀ hα0, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 hαb
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hx2 : 2 ≤ x := by
    rw [← Real.log_le_log_iff two_pos hx0, hlogx]
    nlinarith
  have hMx : x / 2 ≤ (boxSide d k α : ℝ) := by
    have h1 := Nat.lt_floor_add_one (x / 2)
    have h2 : (boxSide d k α : ℝ) = 2 * (⌊x / 2⌋₊ : ℝ) + 1 := by
      unfold boxSide
      rw [← hε, ← hb, ← neg_div, ← hx]
      push_cast
      ring
    rw [h2]
    linarith
  -- the number of processed vertices
  have hεB : 0 < ε ^ B := pow_pos hε0 _
  have hinv : (1 : ℝ) ≤ ε⁻¹ ^ B := one_le_pow₀ ((one_le_inv₀ hε0).2 (by linarith))
  have hLlo : ε⁻¹ ^ B ≤ (seedL d k α : ℝ) := Nat.le_ceil _
  have hLhi : (seedL d k α : ℝ) ≤ 2 * ε⁻¹ ^ B := by
    have h1 : (seedL d k α : ℝ) < ε⁻¹ ^ B + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hL0 : (0 : ℝ) < seedL d k α := (lt_of_lt_of_le one_pos hinv).trans_le hLlo
  set ρ : ℝ := (boxSide d k α : ℝ) / (100 * (seedL d k α : ℝ)) with hρ
  have hρlo : x * ε ^ B / 400 ≤ ρ := by
    rw [hρ, le_div_iff₀ (by positivity)]
    have h1 : ε ^ B * (seedL d k α : ℝ) ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left hLhi hεB.le).trans (le_of_eq ?_)
      rw [inv_pow]
      field_simp
    calc x * ε ^ B / 400 * (100 * (seedL d k α : ℝ))
        = x * (ε ^ B * (seedL d k α : ℝ)) / 4 := by ring
      _ ≤ x * 2 / 4 := by gcongr
      _ = x / 2 := by ring
      _ ≤ _ := hMx
  have hlow0 : 0 < x * ε ^ B / 400 := by positivity
  have hlogρ : -(b / α) * Real.log ε + B * Real.log ε - Real.log 400 ≤ Real.log ρ := by
    have := Real.log_le_log hlow0 hρlo
    rwa [Real.log_div (by positivity) (by norm_num), Real.log_mul hx0.ne' hεB.ne', hlogx,
      Real.log_pow] at this
  have h400 : 0 ≤ Real.log 400 := Real.log_nonneg (by norm_num)
  have hρ1 : 1 ≤ ρ := by
    refine le_trans ?_ hρlo
    rw [le_div_iff₀ (by norm_num), one_mul, ← Real.log_le_log_iff (by norm_num) (by positivity),
      Real.log_mul hx0.ne' hεB.ne', hlogx, Real.log_pow]
    have h512 : Real.log 400 ≤ 9 * Real.log 2 := by
      have h : Real.log 400 ≤ Real.log (2 ^ 9) := Real.log_le_log (by norm_num) (by norm_num)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    nlinarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ1
  -- the tail
  have hprob : IsProbabilityMeasure (stepLaw d α) := Short.StepLawFacts.prob α (fun y => (hP y).1) hsum
  have hcompl : 1 - (stepLaw d α).real (shortSteps d k α) = Short.tailMass d α ρ := by
    rw [← probReal_compl_eq_one_sub (shortSteps d k α).to_countable.measurableSet]
    unfold Short.tailMass shortSteps
    rw [← hρ]
    congr 1
    ext y
    simp
  rw [hcompl]
  refine ((htail α ⟨hα0, hα4⟩ ρ hρ1).2).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCT.le
  -- `ρ ^ (-α)`
  have hαlog : -(α * Real.log α) ≤ 1 := by
    have h := Real.abs_log_mul_self_lt α hα0 (by linarith)
    have := neg_le_abs (Real.log α * α)
    linarith [mul_comm (Real.log α) α]
  have hBα : -(B * α * Real.log ε) ≤ B * (|Real.log c| + 1) := by
    have h1 : Real.log c + Real.log α ≤ Real.log ε := by
      rw [← Real.log_mul hc.ne' hα0.ne']
      exact Real.log_le_log (mul_pos hc hα0) hεlo
    have h2 : -(α * Real.log c) ≤ |Real.log c| := by
      have h3 : α * -Real.log c ≤ α * |Real.log c| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) hα0.le
      have h4 : α * |Real.log c| ≤ 1 * |Real.log c| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    have h5 : -(α * Real.log ε) ≤ |Real.log c| + 1 := by
      have := mul_le_mul_of_nonneg_left h1 hα0.le
      linarith
    have := mul_le_mul_of_nonneg_left h5 hB0
    linarith
  have hε4 : ε ^ (4 * k + 10) = Real.exp (b * Real.log ε) := by
    rw [hb, Real.exp_nat_mul, Real.exp_log hε0]
  have h400e : (400 : ℝ) = Real.exp (Real.log 400) := (Real.exp_log (by norm_num)).symm
  rw [Real.rpow_def_of_pos hρ0, hε4]
  conv_rhs => rw [h400e]
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left hlogρ hα0.le
  have h2 : α * (-(b / α) * Real.log ε + B * Real.log ε - Real.log 400)
      = -(b * Real.log ε) + B * α * Real.log ε - α * Real.log 400 := by
    field_simp
  have h3 : α * Real.log 400 ≤ Real.log 400 := by
    have := mul_le_mul_of_nonneg_right (show α ≤ 1 by linarith) h400
    linarith
  linarith

end StageB
end ArwLongrange
