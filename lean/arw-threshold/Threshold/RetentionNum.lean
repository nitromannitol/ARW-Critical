/-
The two numerical estimates of the retention bound: the bound per site after the empty
neighbours are averaged out, and the size of its error in the dimension.
-/
import Threshold.Pieces

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

namespace Retention

/-- The bound per site, once the empty neighbours are averaged. `D` is the number of directions,
`a` the number of neighbours in the set, `m` the number of those which are not the origin. -/
lemma num (D s u Q a m : ℝ) (hD : 4 ≤ D) (hs : 0 ≤ s) (hu : 0 ≤ u) (hsu : s + u = 1)
    (ha : a ≤ D) (ham : a ≤ m + 1) (hQ : 0 ≤ Q) :
    s + s * u / D - (2 + 2 * Q) / D ^ 2
      ≤ s + u * (D - a) / D + s * u / D ^ 2 * (u * a + (1 - u / D) * (s * m - 2 * Q)) := by
  have hD0 : 0 < D := by linarith
  have hμ : 0 ≤ 1 - u / D := by
    rw [sub_nonneg, div_le_one hD0]
    linarith
  have hμ1 : 1 - u / D ≤ 1 := by
    have : 0 ≤ u / D := by positivity
    linarith
  have hκ : 0 ≤ s * u / D ^ 2 := by positivity
  have h1 : s * u / D ^ 2 * (u * a + (1 - u / D) * (s * (a - 1) - 2 * Q))
      ≤ s * u / D ^ 2 * (u * a + (1 - u / D) * (s * m - 2 * Q)) := by
    have : s * (a - 1) ≤ s * m := mul_le_mul_of_nonneg_left (by linarith) hs
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hμ)) hκ
  have hslope : s * u / D ^ 2 * (u + (1 - u / D) * s) ≤ u / D := by
    have h3 : u + (1 - u / D) * s ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hμ1 hs
      linarith
    have h4 : s * u / D ^ 2 ≤ u / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have h5 : s * D ≤ D * D := mul_le_mul_of_nonneg_right (by linarith) hD0.le
      have := mul_le_mul_of_nonneg_left h5 hu
      nlinarith
    calc s * u / D ^ 2 * (u + (1 - u / D) * s) ≤ s * u / D ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h3 hκ
      _ ≤ u / D := by rwa [mul_one]
  have h2 : s * u / D ^ 2 * (u * D + (1 - u / D) * (s * (D - 1) - 2 * Q))
      ≤ u * (D - a) / D + s * u / D ^ 2 * (u * a + (1 - u / D) * (s * (a - 1) - 2 * Q)) := by
    have h := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hslope)
    have e : u * (D - a) / D + s * u / D ^ 2 * (u * a + (1 - u / D) * (s * (a - 1) - 2 * Q))
        - s * u / D ^ 2 * (u * D + (1 - u / D) * (s * (D - 1) - 2 * Q))
        = (D - a) * (u / D - s * u / D ^ 2 * (u + (1 - u / D) * s)) := by ring
    linarith
  have h3 : s * u / D - (2 + 2 * Q) / D ^ 2
      ≤ s * u / D ^ 2 * (u * D + (1 - u / D) * (s * (D - 1) - 2 * Q)) := by
    have hs' : s = 1 - u := by linarith
    have e : u * D + (1 - u / D) * (s * (D - 1) - 2 * Q)
        = D + (-s - 2 * Q - u * s + u * s / D + 2 * Q * u / D) := by
      rw [hs']
      field_simp
      ring
    have hX : -(2 + 2 * Q) ≤ -s - 2 * Q - u * s + u * s / D + 2 * Q * u / D := by
      have h4 : 0 ≤ u * s / D := by positivity
      have h5 : 0 ≤ 2 * Q * u / D := by positivity
      have h6 : u * s ≤ 1 :=
        (mul_le_of_le_one_left hs (by linarith)).trans (by linarith)
      linarith
    have hsu1 : s * u ≤ 1 :=
      (mul_le_of_le_one_left hu (by linarith)).trans (by linarith)
    have h7 : s * u / D ^ 2 * (-(2 + 2 * Q)) ≥ -(2 + 2 * Q) / D ^ 2 := by
      have h8 : s * u * (2 + 2 * Q) / D ^ 2 ≤ (2 + 2 * Q) / D ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_of_le_one_left (by linarith) hsu1
      have e1 : s * u / D ^ 2 * (-(2 + 2 * Q)) = -(s * u * (2 + 2 * Q) / D ^ 2) := by ring
      rw [e1, neg_div]
      exact neg_le_neg h8
    have h9 := mul_le_mul_of_nonneg_left hX hκ
    have e2 : s * u / D ^ 2 * D = s * u / D := by field_simp
    have e3 : (-(2 + 2 * Q)) / D ^ 2 = -((2 + 2 * Q) / D ^ 2) := neg_div _ _
    rw [e, mul_add, e2]
    linarith
  linarith

/-- The error of the bound per site is of order `√(log d) / d ^ (3 / 2)`. -/
lemma const (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d →
      (2 + 2 * Real.sqrt (2 * d * Real.log (2 * d / u))) / (2 * (d : ℝ)) ^ 2
        ≤ C * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 0 ≤ -Real.log u := neg_nonneg.2 (Real.log_nonpos hu.le hu1)
  set c := 2 + -Real.log u / Real.log 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hw : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 h2
  refine ⟨2 / Real.sqrt (Real.log 2) + 2 * Real.sqrt (2 * c), by positivity, fun d hd => ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hld : Real.log 2 ≤ Real.log d := Real.log_le_log two_pos hd2
  have hld0 : 0 ≤ Real.log d := h2.le.trans hld
  have hlog : Real.log (2 * d / u) ≤ c * Real.log d := by
    rw [Real.log_div (by positivity) hu.ne', Real.log_mul two_ne_zero hd0.ne']
    have h3 : -Real.log u / Real.log 2 * Real.log 2 ≤ -Real.log u / Real.log 2 * Real.log d :=
      mul_le_mul_of_nonneg_left hld (div_nonneg hL h2.le)
    rw [div_mul_cancel₀ _ h2.ne'] at h3
    rw [hc, add_mul]
    linarith
  set r := Real.sqrt d with hr
  set w := Real.sqrt (Real.log d) with hwdef
  have hr2 : r ^ 2 = d := Real.sq_sqrt hd0.le
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith)
  have hr0 : 0 < r := by linarith
  have hww : Real.sqrt (Real.log 2) ≤ w := Real.sqrt_le_sqrt hld
  have hQ : Real.sqrt (2 * d * Real.log (2 * d / u)) ≤ Real.sqrt (2 * c) * r * w := by
    have h4 : 2 * d * Real.log (2 * d / u) ≤ 2 * c * d * Real.log d := by
      have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * d by positivity)
      linarith
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hpow : (d : ℝ) ^ (3 / 2 : ℝ) = r ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd0, Real.rpow_one,
      ← Real.sqrt_eq_rpow, ← hr, ← hr2]
    ring
  have h2r : 2 ≤ 2 / Real.sqrt (Real.log 2) * r * w := by
    have h5 : Real.sqrt (Real.log 2) ≤ r * w := hww.trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hr1)
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hw]
    linarith
  have h6 : 0 ≤ Real.sqrt (2 * c) * r * w := by positivity
  have h7 : 0 ≤ 2 / Real.sqrt (Real.log 2) * r * w := by positivity
  rw [hpow, ← hr2, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 2 + 2 * Real.sqrt (2 * d * Real.log (2 * d / u))
      ≤ (2 / Real.sqrt (Real.log 2) + 2 * Real.sqrt (2 * c)) * r * w * 4 := by
    have e : (2 / Real.sqrt (Real.log 2) + 2 * Real.sqrt (2 * c)) * r * w * 4
        = 4 * (2 / Real.sqrt (Real.log 2) * r * w) + 8 * (Real.sqrt (2 * c) * r * w) := by ring
    linarith
  rw [hr2]
  have h8 := mul_le_mul_of_nonneg_right key (show (0 : ℝ) ≤ r ^ 3 by positivity)
  refine h8.trans_eq ?_
  rw [← hr2]
  ring

end Retention

end ArwThreshold
