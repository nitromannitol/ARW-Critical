/-
The three sums of the variance computation in closed form, and the elementary bounds on the mean
of the odometer, on the two kernels and on the variance of the main noise terms.
-/
import ArwInterface.VarPieces
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace ArwInterface

/-- The value at `b` of the sum over `1, ..., b` of the cubic polynomial with coefficients
`c0, c1, c2, c3`, written with the classical formulas for the sums of powers. -/
private noncomputable def polyQ (c0 c1 c2 c3 b : ℝ) : ℝ :=
  c0 * b + c1 * (b * (b + 1) / 2) + c2 * (b * (b + 1) * (2 * b + 1) / 6)
    + c3 * (b * (b + 1) / 2) ^ 2

/-- The sum of a cubic polynomial over `1, ..., b`. -/
private lemma sum_poly (c0 c1 c2 c3 : ℝ) (b : ℕ) :
    ∑ j ∈ Finset.Ioc 0 b, (c0 + c1 * (j : ℝ) + c2 * (j : ℝ) ^ 2 + c3 * (j : ℝ) ^ 3)
      = polyQ c0 c1 c2 c3 b := by
  induction b with
  | zero => simp [polyQ]
  | succ b ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le b), ih]
    simp only [polyQ]
    push_cast
    ring

/-- A sum over `1, ..., n` of a function that is a cubic polynomial below `i` and another cubic
polynomial above `i` splits into the two polynomial sums and the term at `i`. -/
private lemma sum_split (f : ℕ → ℝ) (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n)
    (c0 c1 c2 c3 d0 d1 d2 d3 : ℝ)
    (hlo : ∀ j, j < i → f j = c0 + c1 * j + c2 * (j : ℝ) ^ 2 + c3 * (j : ℝ) ^ 3)
    (hhi : ∀ j, i < j → f j = d0 + d1 * j + d2 * (j : ℝ) ^ 2 + d3 * (j : ℝ) ^ 3) :
    (Finset.Icc 1 n).sum f
      = polyQ c0 c1 c2 c3 ((i : ℝ) - 1) + f i + polyQ d0 d1 d2 d3 n
        - polyQ d0 d1 d2 d3 i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h1 : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hA : ∑ j ∈ Finset.Ioc 0 k, f j = polyQ c0 c1 c2 c3 k := by
    have hc : ∀ j ∈ Finset.Ioc 0 k,
        f j = c0 + c1 * j + c2 * (j : ℝ) ^ 2 + c3 * (j : ℝ) ^ 3 :=
      fun j hj => hlo j (by rw [Finset.mem_Ioc] at hj; omega)
    rw [Finset.sum_congr rfl hc]
    exact sum_poly c0 c1 c2 c3 k
  have hB : ∑ j ∈ Finset.Ioc (k + 1) n, f j
      = polyQ d0 d1 d2 d3 n - polyQ d0 d1 d2 d3 (k + 1 : ℕ) := by
    have hc : ∀ j ∈ Finset.Ioc (k + 1) n,
        f j = d0 + d1 * j + d2 * (j : ℝ) ^ 2 + d3 * (j : ℝ) ^ 3 :=
      fun j hj => hhi j (by rw [Finset.mem_Ioc] at hj; omega)
    rw [Finset.sum_congr rfl hc]
    have := Finset.sum_Ioc_consecutive
      (fun j : ℕ => d0 + d1 * (j : ℝ) + d2 * (j : ℝ) ^ 2 + d3 * (j : ℝ) ^ 3)
      (Nat.zero_le (k + 1)) hin
    rw [sum_poly, sum_poly] at this
    linarith
  rw [h1, ← Finset.sum_Ioc_consecutive f (Nat.zero_le (k + 1)) hin,
    Finset.sum_Ioc_succ_top (Nat.zero_le k), hA, hB,
    show ((k + 1 : ℕ) : ℝ) - 1 = k by push_cast; ring]
  ring

/-- The three sums of the variance computation. -/
private lemma varSums_aux : VarSums := by
  intro n i hi hin
  have hL : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- Below `i` the kernel is linear in `j`, above `i` it is affine in `j`.
    refine (sum_split (fun j => greenK n i j) n i hi hin
      0 (2 * ((n : ℝ) + 1 - i) / ((n : ℝ) + 1)) 0 0
      (2 * i * ((n : ℝ) + 1) / ((n : ℝ) + 1)) (-(2 * i / ((n : ℝ) + 1))) 0 0 ?_ ?_).trans ?_
    · intro j hj
      have h : (j : ℝ) ≤ i := by exact_mod_cast hj.le
      simp only [greenK, min_eq_right h, max_eq_left h]
      ring
    · intro j hj
      have h : (i : ℝ) ≤ j := by exact_mod_cast hj.le
      simp only [greenK, min_eq_left h, max_eq_right h]
      ring
    · simp only [greenK, meanOdo, polyQ, min_self, max_self]
      field_simp
      ring
  · -- The square of the kernel is quadratic in `j` on each side of `i`.
    refine (sum_split (fun j => greenK n i j ^ 2) n i hi hin
      0 0 ((2 * ((n : ℝ) + 1 - i) / ((n : ℝ) + 1)) ^ 2) 0
      ((2 * i / ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1) ^ 2)
      (-(2 * (2 * i / ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1)))
      ((2 * i / ((n : ℝ) + 1)) ^ 2) 0 ?_ ?_).trans ?_
    · intro j hj
      have h : (j : ℝ) ≤ i := by exact_mod_cast hj.le
      simp only [greenK, min_eq_right h, max_eq_left h]
      ring
    · intro j hj
      have h : (i : ℝ) ≤ j := by exact_mod_cast hj.le
      simp only [greenK, min_eq_left h, max_eq_right h]
      ring
    · simp only [greenK, meanOdo, polyQ, min_self, max_self]
      field_simp
      ring
  · -- The coefficient is constant on each side of `i`, and the mean is quadratic in `j`.
    refine (sum_split (fun j => signCoef n i j ^ 2 * meanOdo n j) n i hi hin
      0 ((2 - 2 * i / ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1)) (-(2 - 2 * i / ((n : ℝ) + 1)) ^ 2) 0
      0 ((2 * i / ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1)) (-(2 * i / ((n : ℝ) + 1)) ^ 2) 0
      ?_ ?_).trans ?_
    · intro j hj
      simp only [signCoef, meanOdo, ite_eq_left hj, ite_eq_right hj.ne]
      ring
    · intro j hj
      simp only [signCoef, meanOdo, ite_eq_right (Nat.lt_asymm hj), ite_eq_right hj.ne']
      ring
    · simp only [signCoef, meanOdo, polyQ, ite_eq_right (lt_irrefl i), ↓reduceIte]
      field_simp
      ring

/-- The sizes of the kernels and of the variance of the main noise terms. -/
private lemma varBounds_aux : VarBounds := by
  intro n i hi hin
  have hx1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hxn : (i : ℝ) ≤ n := by exact_mod_cast hin
  have hx0 : (0 : ℝ) ≤ i := by linarith
  have hy0 : (0 : ℝ) ≤ (n : ℝ) + 1 - i := by linarith
  have hNpos : (0 : ℝ) < n := by linarith
  have hLpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  -- The mean exceeds `n` because `(i - 1) (n - i) ≥ 0`.
  have hm : (n : ℝ) ≤ meanOdo n i := by
    unfold meanOdo
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hxn)]
  have hm0 : 0 ≤ meanOdo n i := by linarith
  have ht0 : 0 ≤ 2 * (i : ℝ) / ((n : ℝ) + 1) := by positivity
  have ht2 : 2 * (i : ℝ) / ((n : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ hLpos]
    linarith
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, fun h2 => ?_⟩
  · -- The larger of `i` and `L - i` is at least `L / 2`.
    unfold sinkDist meanOdo
    rcases min_cases (i : ℝ) ((n : ℝ) + 1 - i) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · nlinarith [mul_nonneg hx0 (sub_nonneg.2 h')]
    · nlinarith [mul_nonneg hy0 (sub_nonneg.2 h'.le)]
  · unfold sinkDist meanOdo
    rcases min_cases (i : ℝ) ((n : ℝ) + 1 - i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      nlinarith [mul_nonneg hx0 hx0, mul_nonneg hy0 hy0]
  · -- Each factor of the kernel is bounded by the corresponding factor of `i (L - i)` and by `L`.
    intro j hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
    have hy1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hyn : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hp0 : 0 ≤ min (i : ℝ) j := le_min hx0 (by linarith)
    have hpx := min_le_left (i : ℝ) j
    have hpL : min (i : ℝ) j ≤ (n : ℝ) + 1 := by linarith [min_le_right (i : ℝ) j]
    have hqx := le_max_left (i : ℝ) j
    have hq0 : 0 ≤ (n : ℝ) + 1 - max (i : ℝ) j := by linarith [max_le hxn hyn]
    have hqL : (n : ℝ) + 1 - max (i : ℝ) j ≤ (n : ℝ) + 1 := by linarith
    have hqLx : (n : ℝ) + 1 - max (i : ℝ) j ≤ (n : ℝ) + 1 - i := by linarith
    have hG0 : 0 ≤ greenK n i j :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hp0) hq0) hLpos.le
    rw [abs_of_nonneg hG0]
    unfold greenK sinkDist
    rw [div_le_iff₀ hLpos]
    rcases min_cases (i : ℝ) ((n : ℝ) + 1 - i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      nlinarith [mul_le_mul_of_nonneg_right hpx hq0, mul_le_mul_of_nonneg_left hqL hx0,
        mul_le_mul_of_nonneg_right hpL hq0, mul_le_mul_of_nonneg_left hqLx hLpos.le]
  · -- The coefficient is `2`, `1` or `0` minus a number between `0` and `2`.
    intro j _
    unfold signCoef
    rw [abs_le]
    split_ifs with h1 h2 <;> (try (exfalso; omega)) <;> constructor <;> linarith
  · -- Upper bound for the variance, from `4 / L ≤ 4 / n`.
    unfold varMain
    have h4 : 4 / ((n : ℝ) + 1) ≤ 4 / n :=
      div_le_div_of_nonneg_left (by norm_num) hNpos (by linarith)
    have h3 : 3 * meanOdo n i ^ 2 / n = (4 / n - 1 / n) * meanOdo n i ^ 2 := by ring
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (meanOdo n i))]
  · -- Lower bound for the variance, from `4 n / L ≥ 8 / 3` for `n ≥ 2` and from `m ≥ n`.
    have h4 : 8 / 3 ≤ 4 / ((n : ℝ) + 1) * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    have e : varMain n i * n = 4 / ((n : ℝ) + 1) * n * meanOdo n i ^ 2
        - 1 / (n : ℝ) * n * meanOdo n i ^ 2 - meanOdo n i * n := by
      unfold varMain
      ring
    rw [one_div_mul_cancel hNpos.ne', one_mul] at e
    have hlow : 2 / 3 * meanOdo n i ^ 2 / n ≤ varMain n i := by
      rw [div_le_iff₀ hNpos, e]
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (meanOdo n i)),
        mul_le_mul_of_nonneg_left hm hm0]
    refine ⟨hlow, ?_⟩
    -- The weighted sum is at most `8 m ^ 2 / (3 L) ≤ 8 m ^ 2 / (3 n)`.
    rw [(varSums_aux n i hi hin).2.2]
    have h8 : 8 * meanOdo n i ^ 2 / (3 * ((n : ℝ) + 1)) ≤ 8 * meanOdo n i ^ 2 / (3 * n) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have e8 : 8 * meanOdo n i ^ 2 / (3 * n) = 4 * (2 / 3 * meanOdo n i ^ 2 / n) := by ring
    have h0 : 0 ≤ 2 * meanOdo n i / (3 * ((n : ℝ) + 1)) :=
      div_nonneg (by linarith) (by positivity)
    linarith

/-- The closed forms of the three sums of the variance computation, and the bounds on the mean of
the odometer, on the kernels and on the variance of the main noise terms. -/
theorem varSums_varBounds_hold : VarSums ∧ VarBounds :=
  ⟨varSums_aux, varBounds_aux⟩

end ArwInterface
