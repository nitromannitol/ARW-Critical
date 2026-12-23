/-
The profile in one coordinate of the test function for detection (`e:detect`, l.624-632): flat,
with quadratic caps of width `m`.  Also the symmetry of the walk matrix in a sum.
-/
import ArwStacks.Green

open ArwMonotonicity ArwDensity
open scoped Matrix

namespace ArwStacks

namespace Detection

variable {d : ℕ}

/-- The walk matrix is symmetric, so `I - P` moves from one factor of a sum to the other. -/
lemma sum_mul_sub_walk (V : Finset (Site d)) (φ u : V → ℝ) :
    ∑ x, φ x * (u x - (walk d V *ᵥ u) x) = ∑ x, (φ x - (walk d V *ᵥ φ) x) * u x := by
  have hsym : (walk d V)ᵀ = walk d V := by
    ext i j
    have h : Adj (j : Site d) (i : Site d) ↔ Adj (i : Site d) (j : Site d) := by
      unfold Adj
      rw [Finset.sum_congr rfl fun k _ => show ((j : Site d) k - (i : Site d) k).natAbs
        = ((i : Site d) k - (j : Site d) k).natAbs by omega]
    simp only [Matrix.transpose_apply, walk, Matrix.of_apply, h]
  have h : φ ⬝ᵥ (walk d V *ᵥ u) = (walk d V *ᵥ φ) ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  simp only [dotProduct] at h
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h]

/-- The distance by which `u` falls short of `m`. -/
def cap (m u : ℤ) : ℝ := ((max (m - u) 0 : ℤ) : ℝ)

lemma cap_nonneg (m u : ℤ) : 0 ≤ cap m u := Int.cast_nonneg (le_max_right _ _)

lemma cap_of_le {m u : ℤ} (h : m ≤ u) : cap m u = 0 := by
  unfold cap
  rw [max_eq_right (by omega), Int.cast_zero]

lemma cap_le {m u : ℤ} (hm : 0 ≤ m) (hu : 0 ≤ u) : cap m u ≤ (m : ℝ) :=
  Int.cast_le.2 (max_le (by omega) hm)

/-- The second difference of the square of `cap` lies in `[0, 2]`. -/
lemma cap_sq_diff (m u : ℤ) :
    0 ≤ cap m (u + 1) ^ 2 + cap m (u - 1) ^ 2 - 2 * cap m u ^ 2 ∧
      cap m (u + 1) ^ 2 + cap m (u - 1) ^ 2 - 2 * cap m u ^ 2 ≤ 2 := by
  have key : 0 ≤ max (m - (u + 1)) 0 ^ 2 + max (m - (u - 1)) 0 ^ 2 - 2 * max (m - u) 0 ^ 2 ∧
      max (m - (u + 1)) 0 ^ 2 + max (m - (u - 1)) 0 ^ 2 - 2 * max (m - u) 0 ^ 2 ≤ 2 := by
    rcases lt_trichotomy u m with h | rfl | h
    · rw [max_eq_left (by omega : 0 ≤ m - (u + 1)), max_eq_left (by omega : 0 ≤ m - (u - 1)),
        max_eq_left (by omega : 0 ≤ m - u)]
      constructor <;> ring_nf <;> omega
    · rw [max_eq_right (by omega : u - (u + 1) ≤ 0), max_eq_left (by omega : 0 ≤ u - (u - 1)),
        max_eq_right (by omega : u - u ≤ 0), sub_sub_cancel]
      norm_num
    · rw [max_eq_right (by omega : m - (u + 1) ≤ 0), max_eq_right (by omega : m - (u - 1) ≤ 0),
        max_eq_right (by omega : m - u ≤ 0)]
      norm_num
  unfold cap
  exact_mod_cast key

/-- The profile in one coordinate, with `t = -1` and `t = r` the two sites next to `[0, r)`. -/
noncomputable def prof (m r t : ℤ) : ℝ :=
  1 - (cap m (t + 1) ^ 2 + cap m (r - t) ^ 2) / (m : ℝ) ^ 2

lemma prof_le_one (m r t : ℤ) : prof m r t ≤ 1 :=
  sub_le_self _ (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

lemma prof_nonneg {m r t : ℤ} (hm : 0 < m) (hmr : 2 * m ≤ r + 1) (h1 : -1 ≤ t) (h2 : t ≤ r) :
    0 ≤ prof m r t := by
  have hm' : (0 : ℝ) < m := Int.cast_pos.2 hm
  have key : cap m (t + 1) ^ 2 + cap m (r - t) ^ 2 ≤ (m : ℝ) ^ 2 := by
    by_cases h : m ≤ t + 1
    · rw [cap_of_le h]
      have := pow_le_pow_left₀ (cap_nonneg m (r - t)) (cap_le hm.le (by omega : 0 ≤ r - t)) 2
      linarith
    · rw [cap_of_le (by omega : m ≤ r - t)]
      have := pow_le_pow_left₀ (cap_nonneg m (t + 1)) (cap_le hm.le (by omega : 0 ≤ t + 1)) 2
      linarith
  unfold prof
  rw [sub_nonneg, div_le_one (pow_pos hm' 2)]
  exact key

lemma prof_end {m r t : ℤ} (hm : 0 < m) (hmr : 2 * m ≤ r + 1) (h : t = -1 ∨ t = r) :
    prof m r t = 0 := by
  have hm' : (m : ℝ) ≠ 0 := (Int.cast_pos.2 hm).ne'
  have h0 : cap m 0 = (m : ℝ) := by
    unfold cap
    rw [sub_zero, max_eq_left hm.le]
  have h1 : cap m (r + 1) = 0 := cap_of_le (by omega)
  unfold prof
  rcases h with rfl | rfl
  · rw [neg_add_cancel, sub_neg_eq_add, h0, h1]
    field_simp
    ring
  · rw [sub_self, h0, h1]
    field_simp
    ring

/-- The profile is concave with second differences of size `m ^ (-2)`. -/
lemma prof_diff (m r t : ℤ) :
    0 ≤ 2 * prof m r t - prof m r (t + 1) - prof m r (t - 1) ∧
      2 * prof m r t - prof m r (t + 1) - prof m r (t - 1) ≤ 4 / (m : ℝ) ^ 2 := by
  have h1 := cap_sq_diff m (t + 1)
  have h2 := cap_sq_diff m (r - t)
  have e : 2 * prof m r t - prof m r (t + 1) - prof m r (t - 1)
      = ((cap m (t + 1 + 1) ^ 2 + cap m (t + 1 - 1) ^ 2 - 2 * cap m (t + 1) ^ 2)
        + (cap m (r - t + 1) ^ 2 + cap m (r - t - 1) ^ 2 - 2 * cap m (r - t) ^ 2))
        / (m : ℝ) ^ 2 := by
    unfold prof
    rw [show t - 1 + 1 = t + 1 - 1 by ring, show r - (t + 1) = r - t - 1 by ring,
      show r - (t - 1) = r - t + 1 by ring]
    ring
  rw [e]
  exact ⟨div_nonneg (add_nonneg h1.1 h2.1) (sq_nonneg _),
    div_le_div_of_nonneg_right (by linarith [h1.2, h2.2]) (sq_nonneg _)⟩

/-- The number of `t < r` below `m`, as a bound for the sum of `(cap / m) ^ 2`. -/
lemma sum_cap_sq_le (m r : ℕ) (hm : 0 < m) :
    ∑ t ∈ Finset.range r, cap m ((t : ℤ) + 1) ^ 2 / (m : ℝ) ^ 2 ≤ m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h : ∀ t : ℕ, cap m ((t : ℤ) + 1) ^ 2 / (m : ℝ) ^ 2 ≤ if t < m then 1 else 0 := by
    intro t
    split
    · rw [div_le_one (pow_pos hm' 2)]
      exact pow_le_pow_left₀ (cap_nonneg _ _)
        ((cap_le (Int.natCast_nonneg m) (by omega)).trans_eq (Int.cast_natCast m)) 2
    · rw [cap_of_le (by omega), zero_pow two_ne_zero, zero_div]
  refine (Finset.sum_le_sum fun t _ => h t).trans ?_
  rw [Finset.sum_boole, Nat.cast_le]
  refine (Finset.card_le_card fun t ht => ?_).trans_eq (Finset.card_range m)
  exact Finset.mem_range.2 (Finset.mem_filter.1 ht).2

lemma sum_one_sub_prof (m r : ℕ) (hm : 0 < m) :
    ∑ t ∈ Finset.Ico (0 : ℤ) r, (1 - prof m r t) ≤ 2 * (m : ℝ) := by
  have e : ∑ t ∈ Finset.Ico (0 : ℤ) r, (1 - prof m r t)
      = ∑ t ∈ Finset.range r, (1 - prof m r t) := by
    rw [Int.Ico_eq_finset_map, Finset.sum_map]
    simp
  have e1 : ∑ t ∈ Finset.range r, (1 - prof m r t)
      = (∑ t ∈ Finset.range r, cap m ((t : ℤ) + 1) ^ 2 / (m : ℝ) ^ 2)
        + ∑ t ∈ Finset.range r, cap m ((r : ℤ) - t) ^ 2 / (m : ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold prof
    rw [sub_sub_cancel, add_div, Int.cast_natCast]
  have e2 : ∑ t ∈ Finset.range r, cap m ((r : ℤ) - t) ^ 2 / (m : ℝ) ^ 2
      = ∑ t ∈ Finset.range r, cap m ((t : ℤ) + 1) ^ 2 / (m : ℝ) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun t : ℕ => cap m ((t : ℤ) + 1) ^ 2 / (m : ℝ) ^ 2) r]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.1 ht
    rw [show ((r - 1 - t : ℕ) : ℤ) + 1 = (r : ℤ) - t by omega]
  rw [e, e1, e2, two_mul]
  exact add_le_add (sum_cap_sq_le m r hm) (sum_cap_sq_le m r hm)

end Detection

end ArwStacks
