/-
The iterates of the offspring generating function `z ↦ 1/(2-z)`: the `l`-step transition numbers
of the branching process from one ancestor, and from `y` ancestors at the states `1` and `2`.
The convolution in the number of ancestors reduces `y` ancestors to one.
-/
import PairedD1.Parity.IterateConv
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory
open scoped ENNReal NNReal

namespace ArwPaired

open Parity IterateConv

private lemma tsum_negBinomial (k : ℕ) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, ENNReal.ofReal (c * (((m + k).choose k : ℝ) * r ^ m)) =
      ENNReal.ofReal (c * (1 / (1 - r) ^ (k + 1))) := by
  have h : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      ((summable_choose_mul_geometric_of_norm_lt_one k h).mul_left c),
    tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one k h]

private lemma tsum_offspring (x : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑' y, (offspring x y : ℝ≥0∞) * ENNReal.ofReal (t ^ y) =
      ENNReal.ofReal ((1 / (2 - t)) ^ x) := by
  cases x with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [offspring_zero]
    · intro y hy
      simp [offspring_zero, hy]
  | succ k =>
    have h : ∀ y, (offspring (k + 1) y : ℝ≥0∞) * ENNReal.ofReal (t ^ y) =
        ENNReal.ofReal ((1 / 2 ^ (k + 1)) * (((y + k).choose k : ℝ) * (t / 2) ^ y)) := by
      intro y
      rw [offspring_coe, ← ENNReal.ofReal_mul (by positivity), Nat.multichoose_eq,
        show k + 1 + y - 1 = k + y by omega, ← Nat.choose_symm_add, add_comm k y, div_pow]
      congr 1
      rw [show k + 1 + y = (k + 1) + y by ring, pow_add]
      field_simp
    rw [tsum_congr h, tsum_negBinomial k (by positivity) (by positivity) (by linarith)]
    congr 1
    rw [one_div_mul_one_div, ← mul_pow, one_div_pow]
    congr 2
    ring

private lemma tsum_iter (l x : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑' y, offspringIter l x y * ENNReal.ofReal (t ^ y) =
      ENNReal.ofReal (((fun w : ℝ => 1 / (2 - w))^[l] t) ^ x) := by
  induction l generalizing t with
  | zero =>
    rw [tsum_eq_single x]
    · simp [offspringIter]
    · intro y hy
      simp [offspringIter, Ne.symm hy]
  | succ l ih =>
    have h0 : (0 : ℝ) ≤ 1 / (2 - t) := by
      have : (0 : ℝ) ≤ 2 - t := by linarith
      positivity
    have h1 : 1 / (2 - t) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    rw [Function.iterate_succ_apply, ← ih h0 h1]
    simp_rw [iter_succ, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun z => ?_
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left, tsum_offspring z ht ht1]

private lemma iter_from_one (l : ℕ) (hl : 1 ≤ l) :
    ∀ n, offspringIter l 1 n =
      ENNReal.ofReal (if n = 0 then aSeq l else aSeq l ^ (n - 1) / ((l : ℝ) + 1) ^ 2) := by
  induction l, hl using Nat.le_induction with
  | base =>
    intro n
    rw [iter_one, offspring_coe, Nat.multichoose_one]
    congr 1
    cases n with
    | zero => norm_num [aSeq]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, show 1 + (m + 1) = m + 2 by ring,
        show aSeq 1 = 1 / 2 by norm_num [aSeq], pow_add, one_div_pow]
      push_cast
      ring
  | succ l hl ih =>
    intro n
    have ha0 : 0 ≤ aSeq l := by
      unfold aSeq
      positivity
    have ha2 : aSeq l / 2 < 1 := by
      have : aSeq l ≤ 1 := by
        unfold aSeq
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hterm : ∀ m : ℕ, offspringIter l 1 (m + 1) * offspring (m + 1) n =
        ENNReal.ofReal (1 / (((l : ℝ) + 1) ^ 2 * 2 ^ (n + 1)) *
          (((m + n).choose n : ℝ) * (aSeq l / 2) ^ m)) := by
      intro m
      rw [ih, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, offspring_coe,
        ← ENNReal.ofReal_mul (by positivity), Nat.multichoose_eq,
        show m + 1 + n - 1 = m + n by omega, show m + 1 + n = m + (n + 1) by ring,
        pow_add, div_pow]
      congr 1
      field_simp
    have hval : 1 / (((l : ℝ) + 1) ^ 2 * 2 ^ (n + 1)) * (1 / (1 - aSeq l / 2) ^ (n + 1)) =
        ((l : ℝ) + 1) ^ (n + 1) / (((l : ℝ) + 1) ^ 2 * ((l : ℝ) + 2) ^ (n + 1)) := by
      have h2 : 1 - aSeq l / 2 = ((l : ℝ) + 2) / (2 * ((l : ℝ) + 1)) := by
        unfold aSeq
        field_simp
        ring
      rw [h2, div_pow, mul_pow]
      field_simp
    have ha' : aSeq (l + 1) = ((l : ℝ) + 1) / ((l : ℝ) + 2) := by
      unfold aSeq
      push_cast
      ring
    rw [iter_succ, tsum_eq_zero_add' ENNReal.summable, tsum_congr hterm,
      tsum_negBinomial n (by positivity) (by positivity) ha2, hval, ih, ite_eq_left rfl]
    cases n with
    | zero =>
      rw [offspring_zero, ite_eq_left rfl, ite_eq_left rfl, ENNReal.coe_one, mul_one,
        ← ENNReal.ofReal_add ha0 (by positivity), ha']
      congr 1
      unfold aSeq
      field_simp
      ring
    | succ k =>
      rw [offspring_zero, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k),
        ENNReal.coe_zero, mul_zero, zero_add, Nat.add_sub_cancel, ha', div_pow]
      congr 1
      push_cast
      field_simp
      ring

private lemma iter_low (l : ℕ) (hl : 1 ≤ l) (y : ℕ) :
    offspringIter l y 0 = ENNReal.ofReal (aSeq l ^ y) ∧
    offspringIter l y 1 =
      ENNReal.ofReal (aSeq l ^ y * ((y : ℝ) / (aSeq l * ((l : ℝ) + 1) ^ 2))) ∧
    offspringIter l y 2 =
      ENNReal.ofReal (aSeq l ^ y * ((y : ℝ) / ((l : ℝ) + 1) ^ 2 +
        ((Nat.choose y 2 : ℕ) : ℝ) / (aSeq l ^ 2 * ((l : ℝ) + 1) ^ 4))) := by
  have ha : 0 < aSeq l := by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    unfold aSeq
    positivity
  have one0 : offspringIter l 1 0 = ENNReal.ofReal (aSeq l) := by
    rw [iter_from_one l hl, ite_eq_left rfl]
  have one1 : offspringIter l 1 1 = ENNReal.ofReal (1 / ((l : ℝ) + 1) ^ 2) := by
    rw [iter_from_one l hl, ite_eq_right one_ne_zero, Nat.sub_self, pow_zero]
  have one2 : offspringIter l 1 2 = ENNReal.ofReal (aSeq l / ((l : ℝ) + 1) ^ 2) := by
    rw [iter_from_one l hl, ite_eq_right two_ne_zero, show 2 - 1 = 1 from rfl, pow_one]
  induction y with
  | zero => simp [iter_zero]
  | succ y ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hc : (y + 1).choose 2 = y + y.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    refine ⟨?_, ?_, ?_⟩
    · rw [iter_conv]
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      rw [h0, one0, ← ENNReal.ofReal_mul (by positivity), pow_succ]
    · rw [iter_conv]
      simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, zero_add]
      rw [h0, h1, one0, one1, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    · rw [iter_conv]
      simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, zero_add, one_add_one_eq_two]
      rw [h0, h1, h2, one0, one1, one2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hc]
      congr 1
      push_cast
      field_simp
      ring

theorem IterateOne_holds : IterateOne := by
  intro l hl
  refine ⟨fun z hz hz1 => ?_, ?_, fun x => ?_, fun y => (iter_low l hl y).2.1,
    fun y => (iter_low l hl y).2.2⟩
  · rw [tsum_iter l 1 hz hz1, pow_one]
  · rw [iter_from_one l hl, ite_eq_left rfl]
  · rw [iter_from_one l hl, ite_eq_right (Nat.succ_ne_zero x), Nat.add_sub_cancel]

end ArwPaired
