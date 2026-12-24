import PeriodicBall.Root

/-!
# Row 2: the radial profile grows quadratically at `R`

With `t = s / R` and `w = R / s` the difference of the profile at `s` and at `R` is
`(s - R)² + 2 R² (t - 1 - log t)` for `d = 2` and `(s - R)² + (2 R² / m) (w ^ m - 1 + m (t - 1))`
for `d = m + 2`. The last factor is nonnegative and at most a constant times `(t - 1)²` for `w ≤ 2`.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

/-- `(w - 1) (w ^ m - 1)` is at most quadratic for `0 ≤ w ≤ 2`. -/
private theorem sub_one_mul_pow_sub_one_le (m : ℕ) {w : ℝ} (h0 : 0 ≤ w) (h2 : w ≤ 2) :
    (w - 1) * (w ^ m - 1) ≤ m * 2 ^ m * (w - 1) ^ 2 := by
  have hS : ∑ i ∈ Finset.range m, w ^ i ≤ m * 2 ^ m := by
    have h : ∀ i ∈ Finset.range m, w ^ i ≤ (2 : ℝ) ^ m := fun i hi =>
      (pow_le_pow_left₀ h0 h2 i).trans
        (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le)
    simpa using Finset.sum_le_card_nsmul _ _ _ h
  calc (w - 1) * (w ^ m - 1) = (∑ i ∈ Finset.range m, w ^ i) * (w - 1) ^ 2 := by
        rw [← geom_sum_mul w m]; ring
    _ ≤ m * 2 ^ m * (w - 1) ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg _)

/-- The remainder is nonnegative. -/
private theorem remainder_nonneg (m : ℕ) {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (htw : t * w = 1) :
    0 ≤ w ^ m - 1 + m * (t - 1) := by
  have hB : 1 + (m : ℝ) * (w - 1) ≤ w ^ m := by
    simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ w - 1 by linarith) m
  have hs : 0 ≤ (w - 1) + (t - 1) := by nlinarith [sq_nonneg (t - w), sq_nonneg (t + w)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hs]

/-- The remainder is at most quadratic. -/
private theorem remainder_le (m : ℕ) {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (htw : t * w = 1)
    (h2 : w ≤ 2) :
    w ^ m - 1 + m * (t - 1) ≤ 2 * m ^ 2 * 2 ^ m * (t - 1) ^ 2 := by
  have hB : 1 + (m : ℝ) * (t - 1) ≤ t ^ m := by
    simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ t - 1 by linarith) m
  have hpow : t ^ m * w ^ m = 1 := by rw [← mul_pow, htw, one_pow]
  have h1 : w ^ m + m * (t - 1) * w ^ m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hB (pow_pos hw m).le
    rw [hpow] at this
    linarith
  have ht1 : t - 1 = -(t * (w - 1)) := by linear_combination htw
  have hw1 : t * (w - 1) ^ 2 = w * (t - 1) ^ 2 := by
    linear_combination (w - t) * htw
  have hmt : (0 : ℝ) ≤ m * t := by positivity
  calc w ^ m - 1 + m * (t - 1) ≤ m * (t - 1) * (1 - w ^ m) := by linarith
    _ = m * t * ((w - 1) * (w ^ m - 1)) := by rw [ht1]; ring
    _ ≤ m * t * (m * 2 ^ m * (w - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (sub_one_mul_pow_sub_one_le m hw.le h2) hmt
    _ = m ^ 2 * 2 ^ m * (t - 1) ^ 2 * w := by linear_combination (m : ℝ) ^ 2 * 2 ^ m * hw1
    _ ≤ m ^ 2 * 2 ^ m * (t - 1) ^ 2 * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * m ^ 2 * 2 ^ m * (t - 1) ^ 2 := by ring

private theorem profile_two_sub {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    profile 2 R s - profile 2 R R =
      (s - R) ^ 2 + 2 * R ^ 2 * (s / R - 1 - Real.log (s / R)) := by
  rw [Real.log_div hs.ne' hR.ne']
  simp only [profile, if_true]
  field_simp
  ring

private theorem profile_add_two {m : ℕ} (hm : 1 ≤ m) {R s : ℝ} (hs : 0 < s) :
    profile (m + 2) R s = s ^ 2 + 2 * R ^ 2 * (R / s) ^ m / m := by
  have he : s ^ (2 - ((m + 2 : ℕ) : ℝ)) = (s ^ m)⁻¹ := by
    rw [show 2 - ((m + 2 : ℕ) : ℝ) = -(m : ℝ) by push_cast; ring, Real.rpow_neg hs.le,
      Real.rpow_natCast]
  have hc : ((m + 2 : ℕ) : ℝ) - 2 = m := by push_cast; ring
  rw [profile, if_neg (by omega), he, hc, div_pow, pow_add]
  ring

private theorem profile_add_two_sub {m : ℕ} (hm : 1 ≤ m) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    profile (m + 2) R s - profile (m + 2) R R =
      (s - R) ^ 2 + 2 * R ^ 2 / m * ((R / s) ^ m - 1 + m * (s / R - 1)) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [profile_add_two hm hs, profile_add_two hm hR, div_self hR.ne', one_pow]
  generalize (R / s) ^ m = q
  field_simp
  ring

/-- Row 2. -/
theorem row02_holds : Row02 := by
  intro d hd
  have hdiv : ∀ {R s : ℝ}, 0 < R → 0 < s → s / R * (R / s) = 1 := fun hR hs => by
    field_simp
  have hnear : ∀ {R s : ℝ}, 2 ≤ R → s ∈ Set.Icc (R - 1) (R + 1) → 0 < s ∧ R / s ≤ 2 := by
    intro R s hR hs
    have h0 : 0 < s := by linarith [hs.1]
    exact ⟨h0, (div_le_iff₀ h0).2 (by linarith [hs.1])⟩
  have hsq : ∀ {R s : ℝ}, 0 < R → R ^ 2 * (s / R - 1) ^ 2 = (s - R) ^ 2 := fun hR => by
    field_simp
  rcases Nat.exists_eq_add_of_le' hd with ⟨m, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨5, fun R hR => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
    · have hR0 : 0 < R := by linarith
      rw [profile_two_sub hR0 hs]
      have hl := Real.log_le_sub_one_of_pos (div_pos hs hR0)
      have : 0 ≤ 2 * R ^ 2 * (s / R - 1 - Real.log (s / R)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    · have hR0 : 0 < R := by linarith
      obtain ⟨h0, h2⟩ := hnear hR hs
      rw [profile_two_sub hR0 h0]
      have hl := Real.one_sub_inv_le_log_of_pos (div_pos h0 hR0)
      rw [inv_div] at hl
      have hq : s / R - 1 - (1 - R / s) = (s / R - 1) ^ 2 * (R / s) := by
        linear_combination (2 - s / R) * hdiv hR0 h0
      have h3 : s / R - 1 - Real.log (s / R) ≤ (s / R - 1) ^ 2 * 2 := by
        have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (s / R - 1))
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * R ^ 2 by positivity)
      have h5 := hsq (s := s) hR0
      linarith
  · refine ⟨1 + m * 2 ^ (m + 2), fun R hR => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
    · have hR0 : 0 < R := by linarith
      rw [profile_add_two_sub hm hR0 hs]
      have := mul_nonneg (show 0 ≤ 2 * R ^ 2 / m by positivity)
        (remainder_nonneg m (div_pos hs hR0) (div_pos hR0 hs) (hdiv hR0 hs))
      linarith
    · have hR0 : 0 < R := by linarith
      obtain ⟨h0, h2⟩ := hnear hR hs
      rw [profile_add_two_sub hm hR0 h0]
      have h4 := mul_le_mul_of_nonneg_left
        (remainder_le m (div_pos h0 hR0) (div_pos hR0 h0) (hdiv hR0 h0) h2)
        (show 0 ≤ 2 * R ^ 2 / m by positivity)
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have h5 : 2 * R ^ 2 / m * (2 * m ^ 2 * 2 ^ m * (s / R - 1) ^ 2) =
          m * 2 ^ (m + 2) * (s - R) ^ 2 := by
        rw [← hsq (s := s) hR0, pow_add]
        generalize (s / R - 1) ^ 2 = q
        field_simp
      linarith

end LaplacianGrowth.PeriodicBall
