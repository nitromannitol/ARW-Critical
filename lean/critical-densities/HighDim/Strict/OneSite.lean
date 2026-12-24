/-
One site of the comparison of the marked edges with independent coins. Two letters are drawn
uniformly and independently from a finite alphabet of `D` letters. For weights `c l` in `[0, 1]`
on a set `S` of letters, the mean of the product of the factors `1 - c l` over the letters of `S`
which are hit is at most the product of `1 - c l * a`, where `a = 1 - (1 - 1/D)²` is the
probability that a given letter is hit. Each factor is written as `(1 - c l) + c l * (1 - I l)`;
after expansion, the probability that none of `k` given letters is hit is `(1 - k/D)²`, which
by Bernoulli's inequality is at most `(1 - 1/D)^(2k)`.
Lines of the text: l.235 of driven.tex.
-/
import HighDim.Strict.Pieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

/-- The number of pairs of letters which both avoid a set `t` is `(D - #t)²`. -/
private lemma count_free {L : Type} [Fintype L] [DecidableEq L] (t : Finset L) :
    ∑ p : L × L, ((if p.1 ∈ t then (0 : ℝ) else 1) * (if p.2 ∈ t then 0 else 1))
      = ((Fintype.card L : ℝ) - t.card) ^ 2 := by
  have h : ∑ x : L, (if x ∈ t then (0 : ℝ) else 1) = (Fintype.card L : ℝ) - t.card := by
    have e : ∀ x : L, (if x ∈ t then (0 : ℝ) else 1) = 1 - if x ∈ t then 1 else 0 := fun x => by
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter]
    simp
  rw [← h, sq, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type]

/-- The product over `t` of the indicators that no letter of the pair is `l` is the indicator
that both letters avoid `t`. -/
private lemma prod_free {L : Type} [DecidableEq L] (p : L × L) (t : Finset L) :
    ∏ l ∈ t, (if p.1 = l ∨ p.2 = l then (0 : ℝ) else 1)
      = (if p.1 ∈ t then 0 else 1) * (if p.2 ∈ t then 0 else 1) := by
  by_cases h1 : p.1 ∈ t
  · rw [Finset.prod_eq_zero h1 (by simp)]
    simp [h1]
  by_cases h2 : p.2 ∈ t
  · rw [Finset.prod_eq_zero h2 (by simp)]
    simp [h2]
  rw [Finset.prod_eq_one]
  · simp [h1, h2]
  intro l hl
  exact ite_eq_right (by rintro (h | h) <;> subst h <;> contradiction)

/-- Expansion of the product for one pair of letters over the subsets of `S`. -/
private lemma factor_split {L : Type} [DecidableEq L] (S : Finset L) (c : L → ℝ) (p : L × L) :
    ∏ l ∈ S, (if p.1 = l ∨ p.2 = l then 1 - c l else 1)
      = ∑ t ∈ S.powerset, (∏ l ∈ t, c l) * ((if p.1 ∈ t then 0 else 1) *
          (if p.2 ∈ t then 0 else 1)) * ∏ l ∈ S \ t, (1 - c l) := by
  have e : ∀ l, (if p.1 = l ∨ p.2 = l then 1 - c l else 1)
      = c l * (if p.1 = l ∨ p.2 = l then 0 else 1) + (1 - c l) := fun l => by
    split_ifs <;> ring
  rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, prod_free]

/-- Expansion of the product of `1 - c l * a` over the subsets of `S`. -/
private lemma rhs_split {L : Type} [DecidableEq L] (S : Finset L) (c : L → ℝ) (D : ℝ) :
    ∏ l ∈ S, (1 - c l * hit D)
      = ∑ t ∈ S.powerset, (∏ l ∈ t, c l) * ((1 - 1 / D) ^ 2) ^ t.card
          * ∏ l ∈ S \ t, (1 - c l) := by
  have e : ∀ l, 1 - c l * hit D = c l * (1 - 1 / D) ^ 2 + (1 - c l) := fun l => by
    unfold hit
    ring
  rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- Bernoulli's inequality, squared: `(1 - k/n)² ≤ (1 - 1/n)^(2k)` for `k ≤ n`. -/
private lemma bernoulli_sq (n k : ℕ) (hk : k ≤ n) (hn : 0 < n) :
    ((n : ℝ) - k) ^ 2 / (n : ℝ) ^ 2 ≤ ((1 - 1 / (n : ℝ)) ^ 2) ^ k := by
  have hD : (0 : ℝ) < n := by exact_mod_cast hn
  have hD1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ 1 - (k : ℝ) / n := by
    rw [sub_nonneg, div_le_one hD]
    exact_mod_cast hk
  have h1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hD]
    exact hD1
  have hb : 1 - (k : ℝ) / n ≤ (1 - 1 / n) ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / n) by linarith) k
    calc 1 - (k : ℝ) / n = 1 + k * -(1 / n) := by ring
      _ ≤ (1 + -(1 / n)) ^ k := this
      _ = (1 - 1 / n) ^ k := by ring
  calc ((n : ℝ) - k) ^ 2 / (n : ℝ) ^ 2 = (1 - (k : ℝ) / n) ^ 2 := by
        rw [one_sub_div hD.ne', div_pow]
    _ ≤ ((1 - 1 / (n : ℝ)) ^ k) ^ 2 := pow_le_pow_left₀ h0 hb 2
    _ = ((1 - 1 / (n : ℝ)) ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- **One site.** Two uniform letters hit the letters of `S` at most as much in a correlated way
as independent coins of parameter `a = 1 - (1 - 1/D)²`. -/
theorem OneSite_holds : OneSite := by
  intro L _ _ _ S c hc
  have hn : 0 < Fintype.card L := Fintype.card_pos
  simp only [factor_split]
  rw [rhs_split, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, count_free]
  have hA : 0 ≤ ∏ l ∈ t, c l :=
    Finset.prod_nonneg fun l hl => (hc l (Finset.mem_powerset.1 ht hl)).1
  have hB : 0 ≤ ∏ l ∈ S \ t, (1 - c l) :=
    Finset.prod_nonneg fun l hl => sub_nonneg.2 (hc l (Finset.mem_sdiff.1 hl).1).2
  have key := bernoulli_sq _ _ (Finset.card_le_univ t) hn
  calc _ = (∏ l ∈ t, c l) * (((Fintype.card L : ℝ) - t.card) ^ 2 / (Fintype.card L : ℝ) ^ 2)
        * ∏ l ∈ S \ t, (1 - c l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key hA) hB

end ArwHighDim.Strict
