/-
Below the critical slope each row of the test function has a positive constant.
-/
import ConeSandpile.Root

open Finset MeasureTheory intervalIntegral

namespace ConeSandpile

namespace Row

/-- The weight along the row at height `n`. -/
noncomputable def g (n x : ℝ) : ℝ := (n ^ 2 - x ^ 2) / (n ^ 2 + x ^ 2) ^ 2

private lemma g_nonneg {n x : ℝ} (h0 : 0 ≤ x) (h : x ≤ n) : 0 ≤ g n x :=
  div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ h0 h 2)) (sq_nonneg _)

private lemma g_antitone {n : ℝ} (hn : 0 < n) : AntitoneOn (g n) (Set.Icc 0 n) := by
  intro x hx y hy hxy
  have h1 := pow_le_pow_left₀ hx.1 hxy 2
  have h2 := pow_le_pow_left₀ hy.1 hy.2 2
  have h3 : 0 < n ^ 2 + x ^ 2 := by positivity
  exact div_le_div₀ (sub_nonneg.2 (pow_le_pow_left₀ hx.1 hx.2 2)) (by linarith)
    (pow_pos h3 2) (pow_le_pow_left₀ h3.le (by linarith) 2)

private lemma integral_g {n : ℝ} (hn : 0 < n) (L : ℝ) :
    ∫ x in (0 : ℝ)..L, g n x = L / (n ^ 2 + L ^ 2) := by
  have hpos : ∀ x : ℝ, 0 < n ^ 2 + x ^ 2 := fun x => by positivity
  have hd : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (fun x => x / (n ^ 2 + x ^ 2)) (g n x) x := by
    intro x _
    have h := (hasDerivAt_id x).div (((hasDerivAt_pow 2 x)).const_add (n ^ 2)) (hpos x).ne'
    refine h.congr_deriv ?_
    unfold g
    simp only [id_eq]
    push_cast
    ring
  have hc : Continuous (g n) :=
    (continuous_const.sub (continuous_pow 2)).div
      ((continuous_const.add (continuous_pow 2)).pow 2) fun x => pow_ne_zero 2 (hpos x).ne'
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp

/-- A sum of an even function over `(-n, n)`. -/
private lemma sum_even (f : ℤ → ℝ) (hf : ∀ x, f (-x) = f x) (k : ℕ) :
    ∑ x ∈ Ioo (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), f x
      = 2 * (∑ i ∈ range (k + 1), f i) - f 0 := by
  induction k with
  | zero =>
    have : Ioo (-((0 + 1 : ℕ) : ℤ)) ((0 + 1 : ℕ) : ℤ) = {0} := by
      ext x
      simp only [mem_Ioo, mem_singleton]
      omega
    rw [this, sum_singleton, sum_range_one, Nat.cast_zero]
    ring
  | succ k ih =>
    have h : Ioo (-((k + 1 + 1 : ℕ) : ℤ)) ((k + 1 + 1 : ℕ) : ℤ)
        = insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ)
          (Ioo (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ))) := by
      ext x
      simp only [mem_Ioo, mem_insert]
      omega
    rw [h, sum_insert (by simp only [mem_insert, mem_Ioo]; omega),
      sum_insert (by simp only [mem_Ioo]; omega), ih, hf, sum_range_succ _ (k + 1)]
    ring

/-- The whole row is at most `1/n + 1/n^2`. -/
private lemma sum_all_le (k : ℕ) :
    2 * (∑ i ∈ range (k + 1), g (k + 1 : ℕ) i) - g (k + 1 : ℕ) 0
      ≤ 1 / ((k + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  set n : ℝ := ((k + 1 : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by positivity
  have hkn : (k : ℝ) ≤ n := by
    rw [hn]
    exact_mod_cast Nat.le_succ k
  have h0 : g n 0 = 1 / n ^ 2 := by
    unfold g
    field_simp
    ring
  have h1 : ∑ i ∈ range k, g n ((i + 1 : ℕ) : ℝ) ≤ ∫ x in (0 : ℝ)..(k : ℝ), g n x := by
    have h := AntitoneOn.sum_le_integral (x₀ := 0) (a := k) (f := g n)
      ((g_antitone hn0).mono (by rw [zero_add]; exact Set.Icc_subset_Icc_right hkn))
    simpa only [zero_add] using h
  have h2 : (k : ℝ) / (n ^ 2 + (k : ℝ) ^ 2) ≤ 1 / (2 * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n - k)]
  rw [integral_g hn0] at h1
  rw [sum_range_succ', Nat.cast_zero, h0]
  have h3 : 2 * (1 / (2 * n)) = 1 / n := by
    field_simp
  linarith

/-- The part of the row inside the cone is at least twice the integral up to `L`. -/
private lemma sum_cone_ge {n L : ℝ} (hn : 0 < n) (hL : 0 ≤ L) {k : ℕ} (hk : (k : ℝ) + 1 ≤ n)
    (hLk : L ≤ k + 1) :
    2 * (L / (n ^ 2 + L ^ 2)) - g n 0 ≤ 2 * (∑ i ∈ range (k + 1), g n i) - g n 0 := by
  have h1 : ∫ x in (0 : ℝ)..((k + 1 : ℕ) : ℝ), g n x ≤ ∑ i ∈ range (k + 1), g n i := by
    have h := AntitoneOn.integral_le_sum (x₀ := 0) (a := k + 1) (f := g n)
      ((g_antitone hn).mono (by
        rw [zero_add]
        exact Set.Icc_subset_Icc_right (by exact_mod_cast hk)))
    simpa only [zero_add] using h
  have h2 : ∫ x in (0 : ℝ)..L, g n x ≤ ∫ x in (0 : ℝ)..((k + 1 : ℕ) : ℝ), g n x := by
    have hc : Continuous (g n) :=
      (continuous_const.sub (continuous_pow 2)).div
        ((continuous_const.add (continuous_pow 2)).pow 2) fun x =>
          pow_ne_zero 2 (by positivity)
    refine integral_mono_interval le_rfl hL (by exact_mod_cast hLk) ?_
      (hc.intervalIntegrable _ _)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    have hx2 : x ≤ n := hx.2.trans (by exact_mod_cast hk)
    exact g_nonneg hx.1.le hx2
  rw [integral_g hn] at h2
  linarith

/-- The row bound, for any `L` below `n` and below `n / a`. -/
private lemma row_bound {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hLn : L ≤ (k + 1 : ℕ)) (hLa : a * L ≤ (k + 1 : ℕ)) :
    2 * m * (L / (((k + 1 : ℕ) : ℝ) ^ 2 + L ^ 2)) - 1 / ((k + 1 : ℕ) : ℝ)
        - (m + 1) / ((k + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ x ∈ Ioo (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
          PP (x, (k + 1 : ℕ)) / NN (x, (k + 1 : ℕ)) ^ 2
            * (coneConfig a m (x, (k + 1 : ℕ)) - 1) := by
  set n : ℝ := ((k + 1 : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by positivity
  set f : ℤ → ℝ := fun x => g n x with hf
  set f' : ℤ → ℝ := fun x => if a * |(x : ℝ)| ≤ n then g n x else 0 with hf'
  have hterm : ∀ x : ℤ, PP (x, (k + 1 : ℕ)) / NN (x, (k + 1 : ℕ)) ^ 2
      * (coneConfig a m (x, (k + 1 : ℕ)) - 1) = m * f' x - f x := by
    intro x
    have h1 : PP (x, (k + 1 : ℕ)) / NN (x, (k + 1 : ℕ)) ^ 2 = g n x := by
      simp only [PP, NN, g, hn, Int.cast_natCast]
      rw [add_comm ((x : ℝ) ^ 2)]
    have h2 : coneConfig a m (x, (k + 1 : ℕ)) = if a * |(x : ℝ)| ≤ n then m else 0 := by
      simp only [coneConfig, hn, Int.cast_natCast]
    rw [h1, h2]
    simp only [hf, hf']
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => hterm x, sum_sub_distrib, ← mul_sum]
  have heven : ∀ x : ℤ, f (-x) = f x := fun x => by simp [hf, g]
  have heven' : ∀ x : ℤ, f' (-x) = f' x := fun x => by simp [hf', g]
  rw [sum_even f heven k, sum_even f' heven' k]
  have hall : 2 * (∑ i ∈ range (k + 1), f i) - f 0 ≤ 1 / n + 1 / n ^ 2 := by
    have h := sum_all_le k
    simp only [hf, Int.cast_natCast, Int.cast_zero]
    exact h
  -- the last index inside the cone
  set K : ℕ := min ⌊n / a⌋₊ k with hK
  have hKk : K ≤ k := min_le_right _ _
  have hKn : (K : ℝ) + 1 ≤ n := by
    rw [hn]
    exact_mod_cast Nat.succ_le_succ hKk
  have hKa : ∀ i ∈ range (K + 1), a * (i : ℝ) ≤ n := by
    intro i hi
    have h1 : i ≤ ⌊n / a⌋₊ := le_trans (Nat.lt_succ_iff.1 (mem_range.1 hi)) (min_le_left _ _)
    have h2 : (i : ℝ) ≤ n / a :=
      le_trans (Nat.cast_le.2 h1) (Nat.floor_le (div_nonneg hn0.le ha.le))
    rw [le_div_iff₀ ha] at h2
    linarith
  have hLK : L ≤ K + 1 := by
    rcases le_total ⌊n / a⌋₊ k with h | h
    · rw [hK, min_eq_left h]
      have h1 : L ≤ n / a := by
        rw [le_div_iff₀ ha]
        linarith
      exact h1.trans (Nat.lt_floor_add_one _).le
    · rw [hK, min_eq_right h]
      exact_mod_cast hLn
  have hcone : 2 * (L / (n ^ 2 + L ^ 2)) - f' 0 ≤ 2 * (∑ i ∈ range (k + 1), f' i) - f' 0 := by
    have h1 := sum_cone_ge hn0 hL hKn hLK
    have h2 : ∑ i ∈ range (K + 1), g n i ≤ ∑ i ∈ range (k + 1), f' i := by
      have h3 : ∑ i ∈ range (K + 1), g n i = ∑ i ∈ range (K + 1), f' i := by
        refine sum_congr rfl fun i hi => ?_
        simp only [hf', Int.cast_natCast, Nat.abs_cast, ite_eq_left (hKa i hi)]
      rw [h3]
      refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hKk)) fun i hi _ => ?_
      simp only [hf', Int.cast_natCast]
      split_ifs
      · refine g_nonneg (Nat.cast_nonneg i) ?_
        rw [hn]
        exact_mod_cast (mem_range.1 hi).le
      · exact le_rfl
    linarith
  have h0 : f' 0 = 1 / n ^ 2 := by
    simp only [hf', Int.cast_zero, abs_zero, mul_zero, ite_eq_left hn0.le]
    unfold g
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_left hcone hm
  rw [h0] at h4 ⊢
  have h5 : (m + 1) / n ^ 2 = m * (1 / n ^ 2) + 1 / n ^ 2 := by ring
  linarith

end Row

open Row in
theorem rowPiece : RowPiece := by
  intro a m ha hm h
  have hm0 : 0 ≤ m := by linarith
  rcases le_total 1 a with ha1 | ha1
  · have hroot : a ^ 2 - 2 * m * a + 1 < 0 := by
      have hs : Real.sqrt (m ^ 2 - 1) ^ 2 = m ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      have hs0 := Real.sqrt_nonneg (m ^ 2 - 1)
      have h1 : m - Real.sqrt (m ^ 2 - 1) < 1 := by
        have : m - 1 < Real.sqrt (m ^ 2 - 1) := by
          refine Real.lt_sqrt_of_sq_lt ?_
          nlinarith
        linarith
      have h2 : (a - m - Real.sqrt (m ^ 2 - 1)) * (a - m + Real.sqrt (m ^ 2 - 1)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      nlinarith
    refine ⟨2 * m * a / (1 + a ^ 2) - 1, ?_, fun n hn => ?_⟩
    · rw [sub_pos, lt_div_iff₀ (by positivity)]
      linarith
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    set N : ℝ := ((k + 1 : ℕ) : ℝ) with hN
    have hN0 : 0 < N := by positivity
    have haL : a * (N / a) = N := by
      field_simp
    have hb := row_bound ha hm0 k (L := N / a) (div_nonneg hN0.le ha.le)
      (div_le_self hN0.le ha1) haL.le
    have e : 2 * m * ((N / a) / (N ^ 2 + (N / a) ^ 2)) - 1 / N
        = (2 * m * a / (1 + a ^ 2) - 1) / N := by
      have : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
      have : a ^ 2 + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [← hN, e] at hb
    exact hb
  · refine ⟨m - 1, by linarith, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    set N : ℝ := ((k + 1 : ℕ) : ℝ) with hN
    have hN0 : 0 < N := by positivity
    have hb := row_bound ha hm0 k (L := N) hN0.le le_rfl (mul_le_of_le_one_left hN0.le ha1)
    have e : 2 * m * (N / (N ^ 2 + N ^ 2)) - 1 / N = (m - 1) / N := by
      field_simp
      ring
    rw [← hN, e] at hb
    exact hb

end ConeSandpile
