/-
Elementary inequalities for the relative entropy of two Bernoulli laws.
-/
import Threshold.Pieces

namespace ArwThreshold

/-- The inequality `a - b ≤ a log (a / b)`. -/
lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [hb.le]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos ha hb)) ha.le
  rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at h

/-- The relative entropy is not negative. -/
lemma klBern_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ klBern p q := by
  have h1 := sub_le_mul_log_div hp.1 hq.1
  have h2 := sub_le_mul_log_div (sub_nonneg.2 hp.2) (sub_pos.2 hq.2)
  unfold klBern
  linarith

/-- The relative entropy is at most the `χ²` distance. -/
lemma klBern_le_sq {r t : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    klBern r t ≤ (r - t) ^ 2 / (t * (1 - t)) := by
  have hr1 : 0 < 1 - r := sub_pos.2 hr.2
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hr.1 ht.1)) hr.1.le
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hr1 ht1)) hr1.le
  have h3 : r * (r / t - 1) + (1 - r) * ((1 - r) / (1 - t) - 1)
      = (r - t) ^ 2 / (t * (1 - t)) := by
    have := ht.1.ne'
    have := ht1.ne'
    field_simp
    ring
  unfold klBern
  linarith

/-- A lower bound for the relative entropy which compares the two probabilities. -/
lemma klBern_ge_event {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - Real.exp (-1)) * q - p ≤ klBern p q := by
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hq1 : 0 < 1 - q := sub_pos.2 hq.2
  -- the law with the odds of `q` multiplied by `exp (-1)`
  set Z : ℝ := 1 - q + q * Real.exp (-1) with hZ
  have hZ0 : 0 < Z := add_pos hq1 (mul_pos hq.1 he0)
  set q' : ℝ := q * Real.exp (-1) / Z with hq'
  have hq'0 : 0 < q' := div_pos (mul_pos hq.1 he0) hZ0
  have h1q' : 1 - q' = (1 - q) / Z := by
    rw [hq', eq_div_iff hZ0.ne', sub_mul, div_mul_cancel₀ _ hZ0.ne', hZ]
    ring
  have hq'1 : q' < 1 := by
    have : 0 < 1 - q' := by rw [h1q']; exact div_pos hq1 hZ0
    linarith
  have h0 := klBern_nonneg hp ⟨hq'0, hq'1⟩
  have e1 : p * Real.log (p / q) = p * Real.log (p / q') + p * (-1 - Real.log Z) := by
    rcases hp.1.eq_or_lt with h | h
    · rw [← h]; ring
    have e : p / q = p / q' * (Real.exp (-1) / Z) := by
      have := hq.1.ne'
      have := he0.ne'
      have := hZ0.ne'
      rw [hq']
      field_simp
    rw [e, Real.log_mul (div_pos h hq'0).ne' (div_pos he0 hZ0).ne',
      Real.log_div he0.ne' hZ0.ne', Real.log_exp]
    ring
  have e2 : (1 - p) * Real.log ((1 - p) / (1 - q))
      = (1 - p) * Real.log ((1 - p) / (1 - q')) + (1 - p) * (-Real.log Z) := by
    rcases (sub_nonneg.2 hp.2).eq_or_lt with h | h
    · rw [← h]; ring
    have e : (1 - p) / (1 - q) = (1 - p) / (1 - q') * Z⁻¹ := by
      have := hq1.ne'
      have := hZ0.ne'
      rw [h1q']
      field_simp
    have h2 : 0 < 1 - q' := by linarith
    rw [e, Real.log_mul (div_pos h h2).ne' (inv_ne_zero hZ0.ne'), Real.log_inv]
    ring
  have hlog := Real.log_le_sub_one_of_pos hZ0
  unfold klBern at h0 ⊢
  rw [e1, e2]
  linarith

end ArwThreshold
