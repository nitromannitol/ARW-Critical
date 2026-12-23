module

public import DimRed.Later.Pieces

@[expose] public section

/-! Binomial coefficients near the centre are at least a constant over the square root. -/

namespace DimRed.Later

lemma sixteen_pow_le_centralBinom_sq (n : ℕ) (hn : 1 ≤ n) :
    16 ^ n ≤ 4 * n * (Nat.centralBinom n) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    refine Nat.le_of_mul_le_mul_right (c := n + 1) ?_ (by omega)
    have h1 : 4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2 * (n + 1)
        = 16 * (2 * n + 1) ^ 2 * (Nat.centralBinom n) ^ 2 := by
      have : 4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2 * (n + 1)
          = 4 * ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
      rw [this, hrec]
      ring
    rw [h1]
    calc 16 ^ (n + 1) * (n + 1) = 16 * (n + 1) * 16 ^ n := by ring
      _ ≤ 16 * (n + 1) * (4 * n * (Nat.centralBinom n) ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 16 * (4 * n * (n + 1)) * (Nat.centralBinom n) ^ 2 := by ring
      _ ≤ 16 * (2 * n + 1) ^ 2 * (Nat.centralBinom n) ^ 2 := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
          nlinarith

lemma choose_off_centre (n j : ℕ) (hj : j ≤ n) :
    (Nat.centralBinom n : ℝ) * ((n : ℝ) - (j : ℝ) ^ 2) ≤ ((2 * n).choose (n + j) : ℝ) * n := by
  induction j with
  | zero => simp [Nat.centralBinom_eq_two_mul_choose]
  | succ j ih =>
    have ih := ih (by omega)
    have hrec := Nat.choose_succ_right_eq (2 * n) (n + j)
    have hsub : 2 * n - (n + j) = n - j := by omega
    rw [hsub] at hrec
    have hrecR : ((2 * n).choose (n + j + 1) : ℝ) * ((n : ℝ) + j + 1)
        = ((2 * n).choose (n + j) : ℝ) * ((n : ℝ) - j) := by
      have := congrArg (Nat.cast (R := ℝ)) hrec
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ n)] at this
      push_cast at this
      linarith
    rw [show n + (j + 1) = n + j + 1 by ring]
    push_cast
    by_cases hneg : (n : ℝ) - ((j : ℝ) + 1) ^ 2 ≤ 0
    · have h1 : (Nat.centralBinom n : ℝ) * ((n : ℝ) - ((j : ℝ) + 1) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      exact h1.trans (by positivity)
    · have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := by positivity
      refine le_of_mul_le_mul_right (a := (n : ℝ) + j + 1) ?_ (by positivity)
      have e1 : ((2 * n).choose (n + j + 1) : ℝ) * n * ((n : ℝ) + j + 1)
          = ((2 * n).choose (n + j) : ℝ) * n * ((n : ℝ) - j) := by
        linear_combination (n : ℝ) * hrecR
      rw [e1]
      have h2 := mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ (n : ℝ) - j by linarith)
      refine le_trans ?_ h2
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : ((n : ℝ) - (j : ℝ) ^ 2) * ((n : ℝ) - j)
          - ((n : ℝ) - ((j : ℝ) + 1) ^ 2) * ((n : ℝ) + j + 1) = (j : ℝ) ^ 3 + ((j : ℝ) + 1) ^ 3 := by
        ring
      have : 0 ≤ (j : ℝ) ^ 3 + ((j : ℝ) + 1) ^ 3 := by positivity
      linarith

theorem binomLower_holds : BinomLower := by
  refine ⟨1 / 32, by norm_num, fun L hL t ht1 ht2 k hk => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 32 * L ^ 2 := ⟨_, rfl⟩
  have hL2 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
  have hLn : L ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have htn : t = 2 * n ∨ t = 2 * n + 1 := by omega
  rw [abs_le] at hk
  have hk1 : n ≤ k + L := by omega
  have hk2 : k ≤ n + L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hnR : (n : ℝ) = 32 * (L : ℝ) ^ 2 := by exact_mod_cast hn
  have hcentral : (4 : ℝ) ^ n ≤ 12 * L * (Nat.centralBinom n : ℝ) := by
    have h : (16 : ℝ) ^ n ≤ 4 * n * (Nat.centralBinom n : ℝ) ^ 2 := by
      exact_mod_cast sixteen_pow_le_centralBinom_sq n hn1
    have h16 : (16 : ℝ) ^ n = ((4 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h16, hnR] at h
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h.trans ?_)
    have : (0 : ℝ) ≤ (L : ℝ) ^ 2 * (Nat.centralBinom n : ℝ) ^ 2 := by positivity
    nlinarith
  have hoff : ∀ j, j ≤ L → 31 / 32 * (Nat.centralBinom n : ℝ) ≤ ((2 * n).choose (n + j) : ℝ) := by
    intro j hj
    have h := choose_off_centre n j (hj.trans hLn)
    have hjR : (j : ℝ) ≤ L := by exact_mod_cast hj
    have hj2 : (j : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hjR 2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    refine le_of_mul_le_mul_right (a := (n : ℝ)) (le_trans ?_ h) hn0
    rw [show 31 / 32 * (Nat.centralBinom n : ℝ) * n
        = (Nat.centralBinom n : ℝ) * (31 / 32 * n) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hk3 : 31 / 32 * (Nat.centralBinom n : ℝ) ≤ ((2 * n).choose k : ℝ) := by
    rcases le_total n k with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hoff j (by omega)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.choose_symm_of_eq_add (show 2 * n = k + (n + j) by omega)]
      exact hoff j (by omega)
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hL0 : (0 : ℝ) < L := by linarith
  have hc0 : (0 : ℝ) ≤ (Nat.centralBinom n : ℝ) := by positivity
  have h2n : (2 : ℝ) ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  have key : ∀ x : ℝ, 31 / 32 * (Nat.centralBinom n : ℝ) ≤ x →
      ∀ m : ℝ, 0 < m → m ≤ 2 * 4 ^ n → 1 / 32 / (L : ℝ) ≤ x / m := by
    intro x hx m hm0 hm
    rw [div_le_div_iff₀ hL0 hm0]
    have h1 := mul_le_mul_of_nonneg_right hx hL0.le
    have h2 : 0 ≤ (L : ℝ) * (Nat.centralBinom n : ℝ) := mul_nonneg hL0.le hc0
    nlinarith
  rcases htn with rfl | rfl
  · rw [h2n]
    exact key _ hk3 _ h4 (by linarith)
  · rw [pow_succ, h2n]
    refine key _ (hk3.trans ?_) _ (by positivity) (by linarith)
    exact_mod_cast Nat.choose_le_choose k (Nat.le_succ (2 * n))

end DimRed.Later
