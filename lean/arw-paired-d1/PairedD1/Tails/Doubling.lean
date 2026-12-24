/-
`Doubling` (l.696-700 of paired.tex, 354946d6395c):
`|k (2 n) - 2 k n| ≤ K n ^ b log (2 n)`. `eq:prod` on `[1, 2 n]` for the prefix and the suffix of
length `n` costs `(n + 1) ^ 2 / (2 n + 1)`; with the count bound on `[1, 2 n]` the three events meet.
-/
import PairedD1.Tails.Statements

open Filter ArwMonotonicity ArwDensity ArwHyper ArwPoint ArwThermodynamic.Sandpile
open scoped Topology Classical

namespace ArwPaired

private lemma meet_three {V : Type*} [Fintype V] (p : V → ℝ) (h0 : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    {A B D : V → Prop} [DecidablePred A] [DecidablePred B] [DecidablePred D]
    (h : ∑ y ∈ Finset.univ.filter A, p y + ∑ y ∈ Finset.univ.filter B, p y
      + ∑ y ∈ Finset.univ.filter D, p y < 1) :
    ∃ y, ¬ A y ∧ ¬ B y ∧ ¬ D y := by
  by_contra hc
  have : ∑ y, p y ≤ ∑ y ∈ Finset.univ.filter A, p y + ∑ y ∈ Finset.univ.filter B, p y
      + ∑ y ∈ Finset.univ.filter D, p y := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have := h0 y
    have h' : A y ∨ B y ∨ D y := by
      by_contra h'
      simp only [not_or] at h'
      exact hc ⟨y, h'⟩
    by_cases hA : A y <;> by_cases hB : B y <;> by_cases hD : D y <;> simp_all
  linarith

private lemma mem_seg' (x : ℤ) (n : ℕ) (v : Site 1) : v ∈ seg x n ↔ x ≤ v 0 ∧ v 0 < x + n := by
  simp only [seg, Finset.mem_map, Finset.mem_Ico]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro h
    exact ⟨v 0, h, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

private lemma count_halves (n : ℕ) (y : seg 1 (2 * n) → Bool) :
    countIn (seg 1 (2 * n)) (seg 1 (2 * n)) y
      = countIn (seg 1 (2 * n)) (seg 1 n) y + countIn (seg 1 (2 * n)) (seg ((n : ℤ) + 1) n) y := by
  unfold countIn
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    have hv := (mem_seg' 1 (2 * n) v.1).1 v.2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_seg']
    push_cast at hv ⊢
    constructor
    · rintro ⟨-, h⟩
      rcases lt_or_ge (v.1 0) (1 + (n : ℤ)) with hl | hl
      · exact Or.inl ⟨⟨hv.1, hl⟩, h⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h⟩
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact ⟨hv, h⟩
  · rw [Finset.disjoint_filter]
    intro v _ h1 h2
    have a := (mem_seg' _ _ _).1 h1.1
    have b := (mem_seg' _ _ _).1 h2.1
    omega

theorem Doubling_holds : Doubling := by
  intro chain window tw b c C k hc hC hcount
  set M : ℝ := (1 + (|Real.log (3 * C)| + 1) / c) / Real.log 2 + 1 / c with hM
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hM0 : 0 < M := by positivity
  refine ⟨M * ((2 : ℝ) ^ b + 2), by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2n : 1 ≤ 2 * n := by omega
  obtain ⟨p, hp, -⟩ := chain (2 * n) h2n
  obtain ⟨q, hq, -⟩ := chain n hn
  set t : ℝ := max 1 ((Real.log (C * (6 * n)) + 1) / c) with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := by linarith
  set s : ℝ := t * (n : ℝ) ^ b with hs
  set e : ℝ := C * Real.exp (-(c * t)) with he
  have he0 : 0 ≤ e := by positivity
  -- the three tails on `[1, 2 n]`
  have full := hcount (2 * n) h2n p hp t ht1
  have small : tailP n q (seg 1 n) (k n) s ≤ e := hcount n hn q hq t ht1
  have half : ∀ x : ℤ, 1 ≤ x → x + n ≤ (2 * n : ℕ) + 1 →
      ((n : ℝ) + 1) * (x : ℝ) * (((2 * n : ℕ) : ℝ) - (x : ℝ) - (n : ℝ) + 2) / (((2 * n : ℕ) : ℝ) + 1)
        ≤ (n : ℝ) + 1 → tailP (2 * n) p (seg x n) (k n) s ≤ ((n : ℝ) + 1) * e := by
    intro x hx hxn hfac
    have hw := window (2 * n) n x hn hx hxn p hp q hq {w | s < |(cnt w : ℝ) - k n|}
    have hsm : probP n q 1 n {w | s < |(cnt w : ℝ) - k n|} ≤ e := by
      rw [← tw n n 1 le_rfl (by omega) q (k n) s]
      exact small
    have hsm0 : 0 ≤ probP n q 1 n {w | s < |(cnt w : ℝ) - k n|} :=
      Finset.sum_nonneg fun y _ => hq.1 y
    rw [tw (2 * n) n x hx hxn p (k n) s]
    exact hw.trans (mul_le_mul hfac hsm hsm0 (by positivity))
  have hden : (0 : ℝ) < ((2 * n : ℕ) : ℝ) + 1 := by positivity
  have left := half 1 le_rfl (by push_cast; omega) (by
    rw [div_le_iff₀ hden]; push_cast; nlinarith)
  have right := half ((n : ℤ) + 1) (by omega) (by push_cast; omega) (by
    rw [div_le_iff₀ hden]; push_cast; nlinarith)
  -- their sum is less than one
  have hsum : ((n : ℝ) + 1) * e + ((n : ℝ) + 1) * e + e < 1 := by
    have h3 : Real.log (C * (6 * n)) + 1 ≤ c * t := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 ((Real.log (C * (6 * n)) + 1) / c)) hc.le
      rwa [mul_div_cancel₀ _ hc.ne', ← ht] at this
    have h4 : Real.exp (-(c * t)) ≤ (C * (6 * n))⁻¹ * Real.exp (-1) := by
      have h5 : Real.exp (-(c * t)) ≤ Real.exp (-Real.log (C * (6 * n)) + -1) :=
        Real.exp_le_exp.2 (by linarith)
      rwa [Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at h5
    have h6 : 6 * (n : ℝ) * e ≤ Real.exp (-1) := by
      have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ C * (6 * n) by positivity)
      rw [mul_inv_cancel_left₀ (by positivity : C * (6 * (n : ℝ)) ≠ 0)] at this
      rw [he]; linarith
    have h7 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    nlinarith
  unfold tailP at full left right
  obtain ⟨y, hA, hB, hD⟩ := meet_three p hp.1 hp.2.1
    (lt_of_le_of_lt (add_le_add (add_le_add left right) full) hsum)
  rw [not_lt] at hA hB hD
  set X : ℝ := (countIn (seg 1 (2 * n)) (seg 1 n) y : ℝ) with hX
  set Y : ℝ := (countIn (seg 1 (2 * n)) (seg ((n : ℤ) + 1) n) y : ℝ) with hY
  have hXY : (countIn (seg 1 (2 * n)) (seg 1 (2 * n)) y : ℝ) = X + Y := by
    rw [hX, hY, count_halves, Nat.cast_add]
  rw [hXY] at hD
  have hpow : (((2 * n : ℕ)) : ℝ) ^ b = (2 : ℝ) ^ b * (n : ℝ) ^ b := by
    push_cast; rw [Real.mul_rpow (by norm_num) hn0.le]
  rw [hpow] at hD
  have h8 : |k (2 * n) - 2 * k n| ≤ t * (n : ℝ) ^ b * ((2 : ℝ) ^ b + 2) :=
    calc |k (2 * n) - 2 * k n|
        = |(X - k n) + (Y - k n) - (X + Y - k (2 * n))| := by congr 1; ring
      _ ≤ |(X - k n) + (Y - k n)| + |X + Y - k (2 * n)| := abs_sub _ _
      _ ≤ |X - k n| + |Y - k n| + |X + Y - k (2 * n)| := by
          have := abs_add_le (X - k n) (Y - k n); linarith
      _ ≤ s + s + t * ((2 : ℝ) ^ b * (n : ℝ) ^ b) := add_le_add (add_le_add hA hB) hD
      _ = _ := by rw [hs]; ring
  -- `t` is of the order of `log (2 n)`
  have htM : t ≤ M * Real.log (2 * n) := by
    have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
    have h9 : Real.log (C * (6 * n)) = Real.log (3 * C) + Real.log (2 * n) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    set a : ℝ := (|Real.log (3 * C)| + 1) / c with ha
    have ha0 : 0 ≤ a := by positivity
    have hL0 : 0 ≤ Real.log (2 * n) / c := div_nonneg (by linarith) hc.le
    have h10 : t ≤ 1 + a + Real.log (2 * n) / c := by
      rw [ht]
      refine max_le (by linarith) ?_
      have h11 : (Real.log (C * (6 * n)) + 1) / c ≤ a + Real.log (2 * n) / c := by
        rw [ha, ← add_div, h9]
        refine div_le_div_of_nonneg_right ?_ hc.le
        have := le_abs_self (Real.log (3 * C)); linarith
      linarith
    have h12 : 1 + a ≤ (1 + a) / Real.log 2 * Real.log (2 * n) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2]
      exact mul_le_mul_of_nonneg_left hL (by linarith)
    have h13 : M * Real.log (2 * n)
        = (1 + a) / Real.log 2 * Real.log (2 * n) + Real.log (2 * n) / c := by
      rw [hM]; ring
    linarith
  refine h8.trans ?_
  have h14 : 0 ≤ (n : ℝ) ^ b * ((2 : ℝ) ^ b + 2) := by positivity
  have := mul_le_mul_of_nonneg_right htM h14
  nlinarith [this]

end ArwPaired

#print axioms ArwPaired.Doubling_holds
