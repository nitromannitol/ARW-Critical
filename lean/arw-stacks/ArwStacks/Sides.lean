/-
The three sizes in which dimension one differs from higher dimensions: the side of the large
cube, the number of small cubes used in it, and the bound for the diagonal of the Green matrix.
In dimension at least two they are `r ^ (d + 2)`, `r ^ (d * (d + 1))` and `log (2 m)`.
-/
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ArwStacks

/-- The side of the large cube built from small cubes of side `r`. -/
def bigSide (d r : ℕ) : ℕ := if d = 1 then r * Nat.sqrt r else r ^ (d + 2)

/-- The number `(bigSide d r / r) ^ d` of small cubes of side `r` in the large cube. -/
def manyCount (d r : ℕ) : ℕ := if d = 1 then Nat.sqrt r else r ^ (d * (d + 1))

/-- The size of the diagonal of the Green matrix of a subset of a cube of side `m`. -/
noncomputable def gBound (d m : ℕ) : ℝ := if d = 1 then (m : ℝ) else Real.log (2 * (m : ℝ))

lemma bigSide_one (r : ℕ) : bigSide 1 r = r * Nat.sqrt r := ite_eq_left rfl

lemma manyCount_one (r : ℕ) : manyCount 1 r = Nat.sqrt r := ite_eq_left rfl

lemma gBound_one (m : ℕ) : gBound 1 m = (m : ℝ) := ite_eq_left rfl

lemma bigSide_of_two_le {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : bigSide d r = r ^ (d + 2) :=
  ite_eq_right (by omega)

lemma manyCount_of_two_le {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : manyCount d r = r ^ (d * (d + 1)) :=
  ite_eq_right (by omega)

lemma gBound_of_two_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) : gBound d m = Real.log (2 * (m : ℝ)) :=
  ite_eq_right (by omega)

lemma gBound_nonneg (d : ℕ) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ gBound d m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gBound
  split_ifs
  · exact Nat.cast_nonneg _
  · exact Real.log_nonneg (by linarith)

lemma le_bigSide (d : ℕ) {r : ℕ} (hr : 1 ≤ r) : r ≤ bigSide d r := by
  unfold bigSide
  split_ifs
  · exact Nat.le_mul_of_pos_right r (Nat.sqrt_pos.2 hr)
  · exact Nat.le_self_pow (by omega) r

lemma bigSide_le (d : ℕ) {r : ℕ} (hr : 1 ≤ r) : bigSide d r ≤ r ^ (d + 2) := by
  unfold bigSide
  split_ifs with h
  · subst h
    calc r * Nat.sqrt r ≤ r * r := Nat.mul_le_mul_left r (Nat.sqrt_le_self r)
      _ = r ^ 2 := by ring
      _ ≤ r ^ (1 + 2) := Nat.pow_le_pow_right hr (by norm_num)
  · exact le_rfl

lemma dvd_bigSide (d r : ℕ) : r ∣ bigSide d r := by
  unfold bigSide
  split_ifs
  · exact dvd_mul_right _ _
  · exact dvd_pow_self r (by omega)

lemma bigSide_div_pow (d : ℕ) {r : ℕ} (hr : 1 ≤ r) : (bigSide d r / r) ^ d = manyCount d r := by
  unfold bigSide manyCount
  split_ifs with h
  · subst h
    rw [Nat.mul_div_cancel_left _ hr, pow_one]
  · rw [pow_succ r (d + 1), Nat.mul_div_cancel _ hr, ← pow_mul, mul_comm]

end ArwStacks
