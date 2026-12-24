/-
The tail of the local maximal direction discrepancy, from the maximal Hoeffding inequality.
-/
import ArwPoint.PiecesA

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwPoint

theorem PiecePhi_holds : PiecePhi := by
  intro hmax d _ _ M hM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM
  refine ⟨2 / M, by positivity, 8 * d, fun R hR y t ht => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set n := ⌊M * (R : ℝ) ^ 2⌋₊ with hn
  have h1 : (1 : ℝ) ≤ M * (R : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (by exact_mod_cast hR))
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast h1)
  have hnM : (n : ℝ) ≤ M * (R : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have sub : {a : Site d → ℕ → Fin d × Bool | t < phiDir a M R y} ⊆
      ⋃ e : Fin d × Bool, {a | ∃ l : ℕ, l ≤ 0 + n ∧ 0 ≤ l + n ∧
        t * R ≤ |disc a y e l - disc a y e 0|} := by
    intro a ha
    have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
    have h2 : t * R < ⨆ (e : Fin d × Bool) (l : Fin (n + 1)), |disc a y e l| :=
      (lt_div_iff₀ hR0).1 ha
    obtain ⟨e, he⟩ := exists_lt_of_lt_ciSup h2
    obtain ⟨l, hl⟩ := exists_lt_of_lt_ciSup he
    refine Set.mem_iUnion.2 ⟨e, l, by omega, Nat.zero_le _, ?_⟩
    have h0 : disc a y e 0 = 0 := by simp [disc]
    rw [h0, sub_zero]
    exact hl.le
  have each : ∀ e : Fin d × Bool,
      arrowMeasure d {a | ∃ l : ℕ, l ≤ 0 + n ∧ 0 ≤ l + n ∧
        t * R ≤ |disc a y e l - disc a y e 0|}
        ≤ ENNReal.ofReal (4 * Real.exp (-(2 / M) * t ^ 2)) := by
    intro e
    refine (hmax d y e 0 n (t * R) hn1 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have h3 : 2 / M * t ^ 2 ≤ 2 * (t * R) ^ 2 / n := by
      rw [le_div_iff₀ hn0]
      calc 2 / M * t ^ 2 * n ≤ 2 / M * t ^ 2 * (M * (R : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hnM (by positivity)
        _ = 2 * (t * R) ^ 2 := by
            field_simp
    have h4 : -2 * (t * R) ^ 2 / n = -(2 * (t * R) ^ 2 / n) := by ring
    have h5 : -(2 / M) * t ^ 2 = -(2 / M * t ^ 2) := by ring
    rw [h4, h5]
    exact neg_le_neg h3
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun e _ => each e).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

end ArwPoint
