/-
The rows of the test function: the rows up to `M` give `A log M`, and everything else is bounded
uniformly in `M`.
-/
import ConeSandpile.Root

open Finset

namespace ConeSandpile

namespace Sum

/-- At a site with `|x| < n` of the row at height `n`, the polynomials are in the expected range. -/
private lemma row_bounds {n : ℕ} {x : ℤ} (hx : x ∈ Ioo (-(n : ℤ)) n) :
    |x| < n ∧ 0 ≤ PP (x, n) ∧ PP (x, n) ≤ (n : ℝ) ^ 2 ∧ PP (x, n) ≤ NN (x, n) ∧
      (n : ℝ) ^ 2 ≤ NN (x, n) ∧ NN (x, n) ≤ 2 * (n : ℝ) ^ 2 := by
  have h : |x| < (n : ℤ) := abs_lt.2 (mem_Ioo.1 hx)
  have h1 : (x : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [← sq_abs]
    have : |(x : ℝ)| ≤ n := by exact_mod_cast h.le
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h0 := sq_nonneg (x : ℝ)
  refine ⟨h, ?_⟩
  simp only [PP, NN, Int.cast_natCast]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma GG_row {n : ℕ} {x : ℤ} (hx : x ∈ Ioo (-(n : ℤ)) n) (c : ℝ) :
    GG c (x, n) = PP (x, n) * max (1 / NN (x, n) ^ 2 + 20 / NN (x, n) ^ 3 - c) 0 :=
  ite_eq_left (row_bounds hx).1

private lemma card_row {n : ℕ} (hn : 0 < n) : ((Ioo (-(n : ℤ)) n).card : ℝ) ≤ 2 * n := by
  have : (Ioo (-(n : ℤ)) n).card ≤ 2 * n := by
    rw [Int.card_Ioo]
    omega
  exact_mod_cast this

private lemma sum_row_ge {n : ℕ} (hn : 0 < n) {f : ℤ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ Ioo (-(n : ℤ)) n, -b ≤ f x) : -(2 * n * b) ≤ ∑ x ∈ Ioo (-(n : ℤ)) n, f x := by
  have h1 := card_nsmul_le_sum _ _ _ h
  rw [nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (card_row hn) hb
  linarith

/-- The weighted sum over the row at height `n`. -/
noncomputable def row (a m c : ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ Ioo (-(n : ℤ)) n, GG c (x, n) * (coneConfig a m (x, n) - 1)

private lemma weight {a m : ℝ} (hm : 1 < m) (z : Site) :
    -1 ≤ coneConfig a m z - 1 ∧ coneConfig a m z - 1 ≤ m := by
  unfold coneConfig
  split_ifs <;> constructor <;> linarith

/-- Rows up to `M`: the cut-off term and the term `20 P / N^3` are errors. -/
private lemma row_low {a m A : ℝ} (hm : 1 < m) (hrow : RowBound a m A) {M n : ℕ} (hn : 0 < n)
    (hnM : n ≤ M) :
    A / n - (m + 1) / (n : ℝ) ^ 2 - 40 / (n : ℝ) ^ 2 - 2 * m * n ^ 3 / (16 * (M : ℝ) ^ 4)
      ≤ row a m (1 / (16 * (M : ℝ) ^ 4)) n := by
  set c : ℝ := 1 / (16 * (M : ℝ) ^ 4) with hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM : (n : ℝ) ≤ M := by exact_mod_cast hnM
  have hM0 : (0 : ℝ) < M := by linarith
  have hc0 : 0 < c := by positivity
  have hsplit : row a m c n
      = ∑ x ∈ Ioo (-(n : ℤ)) n,
          PP (x, n) / NN (x, n) ^ 2 * (coneConfig a m (x, n) - 1)
        + ∑ x ∈ Ioo (-(n : ℤ)) n,
          20 * PP (x, n) / NN (x, n) ^ 3 * (coneConfig a m (x, n) - 1)
        + ∑ x ∈ Ioo (-(n : ℤ)) n, -(c * PP (x, n) * (coneConfig a m (x, n) - 1)) := by
    unfold row
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨-, -, -, -, hlo, hhi⟩ := row_bounds hx
    have hN : 0 < NN (x, n) := lt_of_lt_of_le (by positivity) hlo
    have hN2 : NN (x, n) ^ 2 ≤ (2 * (M : ℝ) ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ hN.le (hhi.trans ?_) 2
      nlinarith
    have h1 : c ≤ 1 / NN (x, n) ^ 2 := by
      rw [hc]
      refine one_div_le_one_div_of_le (by positivity) (hN2.trans ?_)
      nlinarith [pow_pos hM0 4]
    have h2 : 0 ≤ 20 / NN (x, n) ^ 3 := by positivity
    rw [GG_row hx, max_eq_left (by linarith)]
    ring
  have h2 : -(40 / (n : ℝ) ^ 2) ≤ ∑ x ∈ Ioo (-(n : ℤ)) n,
      20 * PP (x, n) / NN (x, n) ^ 3 * (coneConfig a m (x, n) - 1) := by
    have h := sum_row_ge hn (f := fun x => 20 * PP (x, n) / NN (x, n) ^ 3
      * (coneConfig a m (x, n) - 1)) (b := 20 / (n : ℝ) ^ 4) (by positivity) fun x hx => by
        obtain ⟨-, hP, -, hPN, hlo, -⟩ := row_bounds hx
        have hN : 0 < NN (x, n) := lt_of_lt_of_le (by positivity) hlo
        have h1 : 20 * PP (x, n) / NN (x, n) ^ 3 ≤ 20 / (n : ℝ) ^ 4 := by
          have h3 : 20 * PP (x, n) / NN (x, n) ^ 3 ≤ 20 / NN (x, n) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_right hPN (sq_nonneg (NN (x, n)))]
          refine h3.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
          have := pow_le_pow_left₀ (by positivity) hlo 2
          rwa [← pow_mul] at this
        have h4 : 0 ≤ 20 * PP (x, n) / NN (x, n) ^ 3 :=
          div_nonneg (by linarith) (by positivity)
        nlinarith [(weight (a := a) hm (x, n)).1]
    have h3 : 2 * (n : ℝ) * (20 / (n : ℝ) ^ 4) ≤ 40 / (n : ℝ) ^ 2 := by
      have h4 : 2 * (n : ℝ) * (20 / (n : ℝ) ^ 4) = 40 / (n : ℝ) ^ 3 := by
        field_simp
        ring
      rw [h4]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hn' (by norm_num))
    linarith
  have h3 : -(2 * m * n ^ 3 / (16 * (M : ℝ) ^ 4)) ≤ ∑ x ∈ Ioo (-(n : ℤ)) n,
      -(c * PP (x, n) * (coneConfig a m (x, n) - 1)) := by
    have h := sum_row_ge hn (f := fun x => -(c * PP (x, n) * (coneConfig a m (x, n) - 1)))
      (b := c * n ^ 2 * m) (mul_nonneg (by positivity) (by linarith)) fun x hx => by
        obtain ⟨-, hP, hPn, -, -, -⟩ := row_bounds hx
        refine neg_le_neg ?_
        refine (mul_le_mul_of_nonneg_left (weight hm (x, n)).2 (mul_nonneg hc0.le hP)).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPn hc0.le) (by linarith)
    have h4 : 2 * (n : ℝ) * (c * n ^ 2 * m) = 2 * m * n ^ 3 / (16 * (M : ℝ) ^ 4) := by
      rw [hc]
      ring
    linarith
  have h1 := hrow n hn
  linarith [hsplit]

/-- Rows above `M`: the weight is at most `21 P / N^2`. -/
private lemma row_high {a m c : ℝ} (hm : 1 < m) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    -(42 / (n : ℝ)) ≤ row a m c n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := sum_row_ge hn (f := fun x => GG c (x, n) * (coneConfig a m (x, n) - 1))
    (b := 21 / (n : ℝ) ^ 2) (by positivity) fun x hx => by
      obtain ⟨-, hP, -, hPN, hlo, -⟩ := row_bounds hx
      have hN : 0 < NN (x, n) := lt_of_lt_of_le (by positivity) hlo
      have hN1 : 1 ≤ NN (x, n) := (one_le_pow₀ hn').trans hlo
      have h0 : 0 ≤ GG c (x, n) := by
        rw [GG_row hx]
        exact mul_nonneg hP (le_max_right _ _)
      have h1 : GG c (x, n) ≤ 21 / (n : ℝ) ^ 2 := by
        have h2 : max (1 / NN (x, n) ^ 2 + 20 / NN (x, n) ^ 3 - c) 0 ≤ 21 / NN (x, n) ^ 2 := by
          refine max_le ?_ (by positivity)
          have h3 : 20 / NN (x, n) ^ 3 ≤ 20 / NN (x, n) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_right₀ hN1 (by norm_num))
          have h4 : 1 / NN (x, n) ^ 2 + 20 / NN (x, n) ^ 2 = 21 / NN (x, n) ^ 2 := by ring
          linarith
        rw [GG_row hx]
        refine (mul_le_mul hPN h2 (le_max_right _ _) hN.le).trans ?_
        have h3 : NN (x, n) * (21 / NN (x, n) ^ 2) = 21 / NN (x, n) := by
          field_simp
        rw [h3]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hlo
      nlinarith [(weight (a := a) hm (x, n)).1]
  have h1 : 2 * (n : ℝ) * (21 / (n : ℝ) ^ 2) = 42 / n := by
    field_simp
    ring
  rwa [h1] at h

/-- Rows above `5 M` vanish. -/
private lemma row_zero {a m : ℝ} {M n : ℕ} (hM : 0 < M) (hn : 5 * M < n) :
    row a m (1 / (16 * (M : ℝ) ^ 4)) n = 0 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hn' : 5 * (M : ℝ) ≤ n := by exact_mod_cast hn.le
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨-, -, -, -, hlo, -⟩ := row_bounds hx
  have hN : (25 : ℝ) * M ^ 2 ≤ NN (x, n) := le_trans (by nlinarith) hlo
  have hN1 : (1 : ℝ) ≤ NN (x, n) := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hN0 : 0 < NN (x, n) := by linarith
  have h1 : 20 / NN (x, n) ^ 3 ≤ 20 / NN (x, n) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hN1 (by norm_num))
  have h2 : 21 / NN (x, n) ^ 2 ≤ 1 / (16 * (M : ℝ) ^ 4) := by
    have h3 : (25 * (M : ℝ) ^ 2) ^ 2 ≤ NN (x, n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hN 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hM0 4]
  have h4 : 1 / NN (x, n) ^ 2 + 20 / NN (x, n) ^ 2 = 21 / NN (x, n) ^ 2 := by ring
  rw [GG_row hx, max_eq_right (by linarith)]
  ring

/-- The sum over the plane is the sum over the rows at heights `1, ..., R`. -/
private lemma tsum_rows {a m c : ℝ} {R : ℕ}
    (hz : ∀ n : ℕ, R < n → ∀ x ∈ Ioo (-(n : ℤ)) n, GG c (x, n) * (coneConfig a m (x, n) - 1) = 0) :
    ∑' z, GG c z * (coneConfig a m z - 1) = ∑ k ∈ range R, row a m c (k + 1) := by
  set F : Site → ℝ := fun z => GG c z * (coneConfig a m z - 1) with hF
  set S : ℕ → Finset Site := fun k =>
    (Ioo (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).image fun x => (x, ((k + 1 : ℕ) : ℤ)) with hS
  have hinj : ∀ y : ℤ, Function.Injective fun x : ℤ => (x, y) := fun y _ _ e => congrArg Prod.fst e
  have hrow : ∀ k, ∑ z ∈ S k, F z = row a m c (k + 1) := fun k =>
    sum_image fun x _ y _ e => hinj _ e
  have hdisj : (range R : Set ℕ).PairwiseDisjoint S := by
    intro k _ l _ hkl
    refine disjoint_left.2 fun z hk hl => hkl ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hk
    obtain ⟨y, -, e⟩ := mem_image.1 hl
    have := congrArg Prod.snd e
    simp only at this
    omega
  rw [tsum_eq_sum (s := (range R).biUnion S), sum_biUnion hdisj]
  · exact sum_congr rfl fun k _ => hrow k
  · intro z hz'
    by_cases hD : |z.1| < z.2
    · obtain ⟨x, y⟩ := z
      simp only at hD
      have hy : 0 < y := lt_of_le_of_lt (abs_nonneg _) hD
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = (n : ℤ) := ⟨y.toNat, by omega⟩
      have hx : x ∈ Ioo (-(n : ℤ)) n := mem_Ioo.2 (abs_lt.1 hD)
      refine hz n (not_le.1 fun hn => hz' ?_) x hx
      have hn1 : n - 1 + 1 = n := by omega
      refine mem_biUnion.2 ⟨n - 1, mem_range.2 (by omega), mem_image.2 ⟨x, ?_, ?_⟩⟩
      · rwa [hn1]
      · rw [hn1]
    · show GG c z * _ = 0
      rw [GG, ite_eq_right hD, zero_mul]

private lemma sum_inv_sq (M : ℕ) : ∑ k ∈ range M, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ M : ℕ, ∑ k ∈ range M, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [sum_range_succ, Nat.cast_add_one]
      have h0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have h1 : 1 / ((M : ℝ) + 1) ^ 2 ≤ 2 / ((M : ℝ) + 1) - 2 / ((M : ℝ) + 1 + 1) := by
        have h2 : 2 / ((M : ℝ) + 1) - 2 / ((M : ℝ) + 1 + 1)
            = 2 / (((M : ℝ) + 1) * ((M : ℝ) + 1 + 1)) := by
          field_simp
          ring
        rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have h1 : (0 : ℝ) ≤ 2 / ((M : ℝ) + 1) := by positivity
  linarith [h M]

private lemma sum_cube (M : ℕ) : ∑ k ∈ range M, ((k : ℝ) + 1) ^ 3 ≤ (M : ℝ) ^ 4 := by
  have h := sum_le_card_nsmul (range M) (fun k : ℕ => ((k : ℝ) + 1) ^ 3) ((M : ℝ) ^ 3)
    fun k hk => by
      have : k + 1 ≤ M := mem_range.1 hk
      have h1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast this
      exact pow_le_pow_left₀ (by positivity) h1 3
  rw [card_range, nsmul_eq_mul] at h
  linarith [show (M : ℝ) * M ^ 3 = M ^ 4 by ring]

end Sum

open _root_.ConeSandpile.Sum in
theorem sumPiece : SumPiece := by
  intro a m A _ hm hA hrow
  refine ⟨2 * (m + 1) + 80 + m / 8 + 168, fun M hM => ?_⟩
  set c : ℝ := 1 / (16 * (M : ℝ) ^ 4) with hc
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hc0 : 0 ≤ c := by positivity
  have hz : ∀ n : ℕ, 5 * M < n → ∀ x ∈ Ioo (-(n : ℤ)) n,
      GG c (x, n) * (coneConfig a m (x, n) - 1) = 0 := by
    intro n hn x hx
    have h0 : row 0 2 c n = 0 := row_zero hM hn
    have h1 : ∀ y ∈ Ioo (-(n : ℤ)) n, GG c (y, n) * (coneConfig 0 2 (y, n) - 1) = GG c (y, n) := by
      intro y _
      have : coneConfig 0 2 (y, (n : ℤ)) = 2 := by
        unfold coneConfig
        rw [ite_eq_left (by simp)]
      rw [this]
      ring
    unfold row at h0
    rw [sum_congr rfl h1] at h0
    have h2 := (sum_eq_zero_iff_of_nonneg fun y hy => by
      rw [GG_row hy]
      exact mul_nonneg (row_bounds hy).2.1 (le_max_right _ _)).1 h0 x hx
    rw [h2, zero_mul]
  rw [tsum_rows (R := 5 * M) hz,
    show 5 * M = M + 4 * M by ring, sum_range_add]
  have hlow : A * (∑ k ∈ range M, 1 / ((k : ℝ) + 1)) - (2 * (m + 1) + 80 + m / 8)
      ≤ ∑ k ∈ range M, row a m c (k + 1) := by
    have h1 : ∀ k ∈ range M,
        A * (1 / ((k : ℝ) + 1)) - (m + 1 + 40) * (1 / ((k : ℝ) + 1) ^ 2)
          - 2 * m * c * ((k : ℝ) + 1) ^ 3 ≤ row a m c (k + 1) := by
      intro k hk
      have h := row_low hm hrow (Nat.succ_pos k) (mem_range.1 hk)
      rw [Nat.succ_eq_add_one, Nat.cast_add_one] at h
      refine le_trans (le_of_eq ?_) h
      rw [hc]
      ring
    refine le_trans ?_ (sum_le_sum h1)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_sq M) (show 0 ≤ m + 1 + 40 by linarith)
    have h3 := mul_le_mul_of_nonneg_left (sum_cube M)
      (mul_nonneg (show 0 ≤ 2 * m by linarith) hc0)
    have h4 : 2 * m * c * (M : ℝ) ^ 4 = m / 8 := by
      rw [hc]
      field_simp
      ring
    linarith
  have hhigh : -168 ≤ ∑ k ∈ range (4 * M), row a m c (M + k + 1) := by
    have h1 : ∀ k ∈ range (4 * M), -(42 / (M : ℝ)) ≤ row a m c (M + k + 1) := by
      intro k _
      refine le_trans (neg_le_neg ?_) (row_high hm hc0 (Nat.succ_pos (M + k)))
      refine div_le_div_of_nonneg_left (by norm_num) hM0 ?_
      exact_mod_cast (show M ≤ M + k + 1 by omega)
    have h2 := card_nsmul_le_sum _ _ _ h1
    rw [card_range, nsmul_eq_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    push_cast
    field_simp
    ring
  linarith

end ConeSandpile
