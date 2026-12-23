module

public import DimRed.Later.Pieces

@[expose] public section

/-! The sum of `|e| · |Δ₂K|` over a square, from the mass of `e` in squares. -/

namespace DimRed.Later

open Finset

lemma tele_inv_six (m N : ℕ) (hmN : m ≤ N) :
    (1 : ℝ) / (m : ℝ) ^ 6
      = (∑ b ∈ Icc m N, (1 / (b : ℝ) ^ 6 - 1 / ((b : ℝ) + 1) ^ 6)) + 1 / ((N : ℝ) + 1) ^ 6 := by
  induction N, hmN using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

lemma tele_inv_one (N : ℕ) :
    ∑ b ∈ Icc 1 N, (1 / (b : ℝ) - 1 / ((b : ℝ) + 1)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

lemma inv_six_step (b : ℕ) (hb : 1 ≤ b) :
    (1 / (b : ℝ) ^ 6 - 1 / ((b : ℝ) + 1) ^ 6) * (b : ℝ) ^ 4
      ≤ 6 * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1)) := by
  have hx : (1 : ℝ) ≤ b := by exact_mod_cast hb
  generalize (b : ℝ) = x at hx ⊢
  have h0 : 0 < x := by linarith
  have h1 : 0 < x + 1 := by linarith
  have hw : 1 / x ^ 6 - 1 / (x + 1) ^ 6 ≤ 6 / (x ^ 6 * (x + 1)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (x + 1) ^ 6 - x ^ 6 ≤ 6 * (x + 1) ^ 5 := by
      have : 6 * (x + 1) ^ 5 - ((x + 1) ^ 6 - x ^ 6)
          = 15 * x ^ 4 + 40 * x ^ 3 + 45 * x ^ 2 + 24 * x + 5 := by ring
      have : 0 ≤ 15 * x ^ 4 + 40 * x ^ 3 + 45 * x ^ 2 + 24 * x + 5 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right key
      (show 0 ≤ x ^ 6 * (x + 1) by positivity)
    nlinarith [this]
  calc (1 / x ^ 6 - 1 / (x + 1) ^ 6) * x ^ 4
      ≤ 6 / (x ^ 6 * (x + 1)) * x ^ 4 := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = 6 / (x ^ 2 * (x + 1)) := by field_simp
    _ ≤ 6 / (x * (x + 1)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith) h1.le
    _ = 6 * (1 / x - 1 / (x + 1)) := by
      field_simp
      ring

lemma sum_square_restrict (N b : ℕ) (hb : b ≤ N) (f : ℕ → ℕ → ℝ) :
    ∑ s ∈ Icc 1 N, ∑ z ∈ Icc 1 N, (if max s z ≤ b then f s z else 0)
      = ∑ s ∈ Icc 1 b, ∑ z ∈ Icc 1 b, f s z := by
  have hf : (Icc 1 N).filter (· ≤ b) = Icc 1 b := by
    ext x
    simp only [mem_filter, mem_Icc]
    omega
  simp only [max_le_iff, ite_and, sum_ite_irrel, sum_const_zero]
  rw [← sum_filter, hf]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, hf]

lemma weighted_square_sum (N : ℕ) (A : ℝ) (e : ℕ → ℕ → ℝ) (hA : 0 ≤ A)
    (h : ∀ b : ℕ, 1 ≤ b → ∑ s ∈ Icc 1 b, ∑ z ∈ Icc 1 b, |e s z| ≤ A * (b : ℝ) ^ 4)
    (hN : 1 ≤ N) :
    ∑ s ∈ Icc 1 N, ∑ z ∈ Icc 1 N, |e s z| / ((max s z : ℕ) : ℝ) ^ 6 ≤ 7 * A := by
  set w : ℕ → ℝ := fun b => 1 / (b : ℝ) ^ 6 - 1 / ((b : ℝ) + 1) ^ 6 with hw
  have hw0 : ∀ b : ℕ, 1 ≤ b → 0 ≤ w b := by
    intro b hb
    have h0 : (0 : ℝ) < b := by exact_mod_cast hb
    simp only [hw, sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ h0.le (by linarith) 6
  have hterm : ∀ s ∈ Icc 1 N, ∀ z ∈ Icc 1 N,
      |e s z| / ((max s z : ℕ) : ℝ) ^ 6
        = (∑ b ∈ Icc 1 N, if max s z ≤ b then |e s z| * w b else 0)
          + |e s z| * (1 / ((N : ℝ) + 1) ^ 6) := by
    intro s hs z hz
    rw [mem_Icc] at hs hz
    have hm : max s z ≤ N := max_le hs.2 hz.2
    have hf : (Icc 1 N).filter (fun b => max s z ≤ b) = Icc (max s z) N := by
      ext x
      simp only [mem_filter, mem_Icc]
      omega
    rw [← sum_filter, hf, ← mul_sum, ← mul_add, ← tele_inv_six _ _ hm, mul_one_div]
  rw [sum_congr rfl fun s hs => sum_congr rfl fun z hz => hterm s hs z hz]
  simp only [sum_add_distrib]
  have hmain : ∑ s ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
      (if max s z ≤ b then |e s z| * w b else 0) ≤ 6 * A := by
    have hswap : ∑ s ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
        (if max s z ≤ b then |e s z| * w b else 0)
        = ∑ b ∈ Icc 1 N, (∑ s ∈ Icc 1 b, ∑ z ∈ Icc 1 b, |e s z|) * w b := by
      rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
      refine sum_congr rfl fun b hb => ?_
      rw [mem_Icc] at hb
      rw [sum_square_restrict N b hb.2 (fun s z => |e s z| * w b), sum_mul]
      exact sum_congr rfl fun s _ => by rw [sum_mul]
    rw [hswap]
    calc ∑ b ∈ Icc 1 N, (∑ s ∈ Icc 1 b, ∑ z ∈ Icc 1 b, |e s z|) * w b
        ≤ ∑ b ∈ Icc 1 N, A * (6 * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1))) := by
          refine sum_le_sum fun b hb => ?_
          rw [mem_Icc] at hb
          calc (∑ s ∈ Icc 1 b, ∑ z ∈ Icc 1 b, |e s z|) * w b
              ≤ A * (b : ℝ) ^ 4 * w b := mul_le_mul_of_nonneg_right (h b hb.1) (hw0 b hb.1)
            _ = A * (w b * (b : ℝ) ^ 4) := by ring
            _ ≤ A * (6 * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left (inv_six_step b hb.1) hA
      _ = A * (6 * (1 - 1 / ((N : ℝ) + 1))) := by rw [← mul_sum, ← mul_sum, tele_inv_one]
      _ ≤ 6 * A := by
          have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
          nlinarith
  have htail : ∑ s ∈ Icc 1 N, ∑ z ∈ Icc 1 N, |e s z| * (1 / ((N : ℝ) + 1) ^ 6) ≤ A := by
    simp only [← sum_mul]
    have h46 : (N : ℝ) ^ 4 ≤ ((N : ℝ) + 1) ^ 6 := by
      calc (N : ℝ) ^ 4 ≤ ((N : ℝ) + 1) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ ≤ ((N : ℝ) + 1) ^ 6 := by
            have : (0 : ℝ) ≤ N := by positivity
            exact pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (∑ s ∈ Icc 1 N, ∑ z ∈ Icc 1 N, |e s z|) * (1 / ((N : ℝ) + 1) ^ 6)
        ≤ A * ((N : ℝ) + 1) ^ 6 * (1 / ((N : ℝ) + 1) ^ 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (h N hN).trans (mul_le_mul_of_nonneg_left h46 hA)
      _ = A := by field_simp
  linarith

theorem ringSum_holds : RingSum := by
  intro Ck
  refine ⟨40 * |Ck|, fun L hL A e K h1 h2 h3 => ?_⟩
  have hA : 0 ≤ A := by
    have := h1 1 le_rfl
    simp at this
    exact (abs_nonneg _).trans this
  set N := 2 * L + 1 with hN
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hpt : ∀ s ∈ Icc 1 N, ∀ z ∈ Icc 1 N, |e s z * lap2 K s z|
      ≤ |Ck| * (|e s z| / ((max s z : ℕ) : ℝ) ^ 6) + |Ck| / (L : ℝ) ^ 4 * |e s z| := by
    intro s hs z hz
    rw [mem_Icc] at hs hz
    have hs1 : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs.1
    have hz1 : (1 : ℤ) ≤ (z : ℤ) := by exact_mod_cast hz.1
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs.1
    have hm1 : (0 : ℝ) < ((max s z : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hs.1 (le_max_left s z)
    have hfirst : 0 ≤ |Ck| * (|e s z| / ((max s z : ℕ) : ℝ) ^ 6) := by positivity
    have hsecond : 0 ≤ |Ck| / (L : ℝ) ^ 4 * |e s z| := by positivity
    rw [abs_mul]
    by_cases hd : (s : ℝ) ^ 2 + (z : ℝ) ^ 2 ≤ ((L : ℝ) - 1) ^ 2
    · have h := h2 s z hs1 hz1 (by exact_mod_cast hd)
      push_cast at h
      have hm6 : ((max s z : ℕ) : ℝ) ^ 6 ≤ ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 3 := by
        have hm2 : ((max s z : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 + (z : ℝ) ^ 2 := by
          rcases le_total s z with hsz | hsz
          · rw [max_eq_right hsz]
            nlinarith [sq_nonneg (s : ℝ)]
          · rw [max_eq_left hsz]
            nlinarith [sq_nonneg (z : ℝ)]
        calc ((max s z : ℕ) : ℝ) ^ 6 = (((max s z : ℕ) : ℝ) ^ 2) ^ 3 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hm2 3
      have hb : |lap2 K s z| ≤ |Ck| / ((max s z : ℕ) : ℝ) ^ 6 := by
        refine h.trans ?_
        calc Ck / ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 3
            ≤ |Ck| / ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 3 :=
              div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hm6
      have := mul_le_mul_of_nonneg_left hb (abs_nonneg (e s z))
      have e1 : |e s z| * (|Ck| / ((max s z : ℕ) : ℝ) ^ 6)
          = |Ck| * (|e s z| / ((max s z : ℕ) : ℝ) ^ 6) := by ring
      linarith
    · have h := h3 s z hs1 hz1 (by exact_mod_cast not_le.mp hd)
      have hb : |lap2 K s z| ≤ |Ck| / (L : ℝ) ^ 4 :=
        h.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
      have := mul_le_mul_of_nonneg_left hb (abs_nonneg (e s z))
      have e1 : |e s z| * (|Ck| / (L : ℝ) ^ 4) = |Ck| / (L : ℝ) ^ 4 * |e s z| := by ring
      linarith
  have hsum := sum_le_sum fun s hs => sum_le_sum fun z hz => hpt s hs z hz
  refine hsum.trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have hw := weighted_square_sum N A e hA h1 (by omega)
  have hS := h1 N (by omega)
  have hN4 : (N : ℝ) ^ 4 ≤ (9 / 4 * (L : ℝ)) ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    rw [hN]
    push_cast
    linarith
  have hsecond : |Ck| / (L : ℝ) ^ 4 * ∑ s ∈ Icc 1 N, ∑ z ∈ Icc 1 N, |e s z|
      ≤ |Ck| * A * (9 / 4) ^ 4 := by
    have hL0 : (0 : ℝ) < L := by linarith
    calc _ ≤ |Ck| / (L : ℝ) ^ 4 * (A * (9 / 4 * (L : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left hN4 hA)) (by positivity)
      _ = |Ck| * A * (9 / 4) ^ 4 := by field_simp
  have hfirst := mul_le_mul_of_nonneg_left hw (abs_nonneg Ck)
  have h0 : 0 ≤ |Ck| * A := mul_nonneg (abs_nonneg _) hA
  nlinarith

end DimRed.Later
