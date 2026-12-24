/-
The series over the times for one value `s` of the positive part is at most `10 s ^ 3`. The terms
up to time `s ^ 2` are at most `2 s` each; beyond it the excess vanishes and the other part is a
tail of the series of `n ^ (-5/2)`, which telescopes.
-/
import DivisibleEndpoint.Statements

namespace DivisibleEndpoint

private theorem rpow_neg_five_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(5 : ℝ) / 2) = (Real.sqrt x ^ 5)⁻¹ := by
  rw [neg_div, Real.rpow_neg hx, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hx]
  norm_num

/-- One step of the telescoping bound. -/
private theorem step {x : ℝ} (hx : 0 < x) :
    (Real.sqrt (x + 1) ^ 5)⁻¹ ≤ (Real.sqrt x ^ 3)⁻¹ - (Real.sqrt (x + 1) ^ 3)⁻¹ := by
  set a := Real.sqrt x with ha
  set b := Real.sqrt (x + 1) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hx
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have h1 : b ^ 2 = a ^ 2 + 1 := by
    rw [ha, hb, Real.sq_sqrt (by linarith), Real.sq_sqrt hx.le]
  have h2 : a ^ 3 * (1 + b ^ 2) ≤ b ^ 5 := by
    have e : b ^ 5 = b ^ 3 * a ^ 2 + b ^ 3 := by
      rw [show b ^ 5 = b ^ 3 * b ^ 2 by ring, h1]; ring
    have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha0.le hab 3
    have h4 : a ^ 3 * b ^ 2 ≤ b ^ 3 * a ^ 2 := by
      have := mul_le_mul_of_nonneg_left hab (show 0 ≤ a ^ 2 * b ^ 2 by positivity)
      linarith
    linarith
  rw [le_sub_iff_add_le]
  have e : (b ^ 5)⁻¹ + (b ^ 3)⁻¹ = (1 + b ^ 2) / b ^ 5 := by
    field_simp
  rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem tail {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∑ n ∈ Finset.Ico N m, (Real.sqrt (n + 1) ^ 5)⁻¹ ≤ (Real.sqrt N ^ 3)⁻¹ := by
  set f : ℕ → ℝ := fun k => (Real.sqrt k ^ 3)⁻¹ with hf
  have h : ∀ n ∈ Finset.Ico N m, (Real.sqrt (n + 1) ^ 5)⁻¹ ≤ f n - f (n + 1) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      exact_mod_cast hN.trans (Finset.mem_Ico.1 hn).1
    simpa only [hf, Nat.cast_add, Nat.cast_one] using step hn0
  refine (Finset.sum_le_sum h).trans ?_
  have h0 : ∀ k, 0 ≤ f k := fun k => by positivity
  rcases le_total N m with hNm | hNm
  · rw [Finset.sum_Ico_eq_sum_range]
    have := Finset.sum_range_sub' (fun k => f (N + k)) (m - N)
    simp only [Nat.add_zero, ← Nat.add_assoc] at this
    rw [this]
    exact sub_le_self _ (h0 _)
  · rw [Finset.Ico_eq_empty_of_le hNm, Finset.sum_empty]
    exact h0 N

/-- **P5.** -/
theorem seriesSum_holds : SeriesSum := by
  refine ⟨10, by norm_num, fun s hs => ?_⟩
  have h0 : ∀ n : ℕ, 0 ≤ term s n := fun n => by
    have : 0 ≤ min s (Real.sqrt n) := le_min hs (Real.sqrt_nonneg _)
    unfold term
    positivity
  refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => h0 _]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m)
    (fun n : ℕ => (n : ℝ) + 1 ≤ s ^ 2)]
  set N := ⌊s ^ 2⌋₊ with hN
  have hNs : (N : ℝ) ≤ s ^ 2 := Nat.floor_le (sq_nonneg s)
  have hsN : s ^ 2 < N + 1 := Nat.lt_floor_add_one _
  -- the times up to `s ^ 2`
  have hfirst : ∑ n ∈ (Finset.range m).filter (fun n : ℕ => (n : ℝ) + 1 ≤ s ^ 2),
      term s (n + 1) ≤ 2 * s ^ 3 := by
    have hcard : ((Finset.range m).filter (fun n : ℕ => (n : ℝ) + 1 ≤ s ^ 2)).card ≤ N := by
      refine (Finset.card_le_card (t := Finset.range N) fun n hn => ?_).trans_eq
        (Finset.card_range N)
      have h1 : n + 1 ≤ N := Nat.le_floor (by exact_mod_cast (Finset.mem_filter.1 hn).2)
      exact Finset.mem_range.2 h1
    have hle : ∀ n ∈ (Finset.range m).filter (fun n : ℕ => (n : ℝ) + 1 ≤ s ^ 2),
        term s (n + 1) ≤ 2 * s := by
      intro n hn
      have h1 := (Finset.mem_filter.1 hn).2
      set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
      have hx0 : 0 < x := by rw [hx]; positivity
      have hr : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
      have hrs : Real.sqrt x ≤ s := by
        rw [← Real.sqrt_sq hs]
        exact Real.sqrt_le_sqrt (by rw [hx]; exact_mod_cast h1)
      have hA : x ^ (-(5 : ℝ) / 2) * min s (Real.sqrt x) ^ 6 ≤ s := by
        rw [min_eq_right hrs, rpow_neg_five_halves hx0.le]
        have e : (Real.sqrt x ^ 5)⁻¹ * Real.sqrt x ^ 6 = Real.sqrt x := by
          field_simp
        rw [e]; exact hrs
      have hB : max (s - Real.sqrt x) 0 ≤ s := max_le (by linarith) hs
      unfold term
      rw [← hx]
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hcard).trans hNs)
      (by positivity : (0 : ℝ) ≤ 2 * s)).trans_eq ?_
    ring
  -- the later times
  have hlater : ∑ n ∈ (Finset.range m).filter (fun n : ℕ => ¬ (n : ℝ) + 1 ≤ s ^ 2),
      term s (n + 1) ≤ s ^ 6 *
        ∑ n ∈ (Finset.range m).filter (fun n : ℕ => ¬ (n : ℝ) + 1 ≤ s ^ 2),
          (Real.sqrt (n + 1) ^ 5)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have h1 := not_le.1 (Finset.mem_filter.1 hn).2
    have hx0 : (0 : ℝ) < n + 1 := by positivity
    have hsr : s ≤ Real.sqrt (n + 1) := by
      rw [← Real.sqrt_sq hs]
      exact Real.sqrt_le_sqrt h1.le
    unfold term
    rw [Nat.cast_add, Nat.cast_one, min_eq_left hsr, max_eq_right (sub_nonpos.2 hsr), add_zero,
      rpow_neg_five_halves hx0.le, mul_comm]
  have hsum : s ^ 6 * ∑ n ∈ (Finset.range m).filter (fun n : ℕ => ¬ (n : ℝ) + 1 ≤ s ^ 2),
      (Real.sqrt (n + 1) ^ 5)⁻¹ ≤ 8 * s ^ 3 := by
    rcases lt_or_ge s 1 with h1 | h1
    · have hall : ∑ n ∈ (Finset.range m).filter (fun n : ℕ => ¬ (n : ℝ) + 1 ≤ s ^ 2),
          (Real.sqrt (n + 1) ^ 5)⁻¹ ≤ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (t := {0} ∪ Finset.Ico 1 m) (fun n hn => ?_) fun _ _ _ => by positivity).trans ?_
        · have := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
          rcases Nat.eq_zero_or_pos n with h | h
          · exact Finset.mem_union_left _ (Finset.mem_singleton.2 h)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨h, this⟩)
        · rw [Finset.sum_union (by simp), Finset.sum_singleton]
          have := tail le_rfl m
          simp only [Nat.cast_one, Real.sqrt_one, one_pow, inv_one] at this
          simp only [Nat.cast_zero, zero_add, Real.sqrt_one, one_pow, inv_one]
          linarith
      have h3 : s ^ 6 ≤ s ^ 3 := pow_le_pow_of_le_one hs h1.le (by norm_num)
      have := mul_le_mul_of_nonneg_left hall (pow_nonneg hs 6)
      have := pow_nonneg hs 3
      linarith
    · have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ h1)
      have htail : ∑ n ∈ (Finset.range m).filter (fun n : ℕ => ¬ (n : ℝ) + 1 ≤ s ^ 2),
          (Real.sqrt (n + 1) ^ 5)⁻¹ ≤ (Real.sqrt N ^ 3)⁻¹ := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico N m) (fun n hn => ?_)
          fun _ _ _ => by positivity).trans (tail hN1 m)
        have h2 := not_le.1 (Finset.mem_filter.1 hn).2
        refine Finset.mem_Ico.2 ⟨?_, Finset.mem_range.1 (Finset.mem_filter.1 hn).1⟩
        have h3 : (N : ℝ) < n + 1 := lt_of_le_of_lt hNs h2
        have h4 : N < n + 1 := by exact_mod_cast h3
        omega
      have hr : s / 2 ≤ Real.sqrt N := by
        rw [← Real.sqrt_sq (show 0 ≤ s / 2 by linarith)]
        refine Real.sqrt_le_sqrt ?_
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        nlinarith
      have hs0 : 0 < s := by linarith
      have hc : (s / 2) ^ 3 ≤ Real.sqrt N ^ 3 := pow_le_pow_left₀ (by positivity) hr 3
      have hinv : (Real.sqrt N ^ 3)⁻¹ ≤ ((s / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) hc
      refine (mul_le_mul_of_nonneg_left (htail.trans hinv) (pow_nonneg hs 6)).trans_eq ?_
      field_simp
      ring
  linarith [hfirst, hlater.trans hsum]

end DivisibleEndpoint
