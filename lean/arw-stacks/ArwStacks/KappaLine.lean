/-
Dimension one: the choice of the scale `K = 2 ^ κ`, where the gain grows like `2 ^ κ` only and the
loss like `κ`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ArwStacks

def KappaLine : Prop :=
  ∀ C4 ε p : ℝ, 0 < C4 → 0 < ε → ε < 1 → 0 < p → ∃ κ : ℕ, 3 ≤ κ ∧
    C4 * (1 + Real.log ((2 : ℝ) ^ κ / ε)) - p * ((2 : ℝ) ^ κ / 4) ^ 1 / 4 ≤ -3

theorem KappaLine_holds : KappaLine := by
  intro C4 ε p hC4 hε hε1 hp
  set L : ℝ := -Real.log ε with hLdef
  have hL : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos hε.le hε1.le)
  obtain ⟨κ, hκ⟩ := exists_nat_ge (max 4 (16 * (C4 * (2 + L) + 3) / p))
  have h4 : 4 ≤ κ := by exact_mod_cast (le_max_left _ _).trans hκ
  have h4R : (4 : ℝ) ≤ κ := by exact_mod_cast h4
  have hκp : 16 * (C4 * (2 + L) + 3) ≤ (κ : ℝ) * p :=
    (div_le_iff₀ hp).1 ((le_max_right _ _).trans hκ)
  refine ⟨κ, by omega, ?_⟩
  have hsq : ∀ j : ℕ, 4 ≤ j → j ^ 2 ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have h1 : 4 * j ≤ j * j := Nat.mul_le_mul_right j hj
      rw [pow_succ 2 j]
      nlinarith
  have hsqR : (κ : ℝ) ^ 2 ≤ (2 : ℝ) ^ κ := by exact_mod_cast hsq κ h4
  have hlog : Real.log ((2 : ℝ) ^ κ / ε) = κ * Real.log 2 + L := by
    rw [Real.log_div (by positivity) hε.ne', Real.log_pow, hLdef, sub_eq_add_neg]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    linarith
  have h5 : C4 * (1 + (κ * Real.log 2 + L)) ≤ C4 * (2 + L) * κ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC4.le
    have h6 : (κ : ℝ) * Real.log 2 ≤ κ := mul_le_of_le_one_right (Nat.cast_nonneg _) h2
    have h7 : L ≤ L * κ := le_mul_of_one_le_right hL (by linarith)
    linarith
  have h8 : 16 * (C4 * (2 + L) + 3) * κ ≤ p * (2 : ℝ) ^ κ := by
    refine (mul_le_mul_of_nonneg_right hκp (Nat.cast_nonneg κ)).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hsqR hp.le)
    ring
  rw [hlog, pow_one]
  linarith

end ArwStacks
