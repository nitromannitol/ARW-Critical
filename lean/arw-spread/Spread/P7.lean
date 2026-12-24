/-
The iteration over the scales `2^j R0`: a finitely supported odometer with a large value at the
origin has a point with value at least the square of a scale, around which it is at most four times
that square.
-/
import Spread.Pieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- If no scale works, the points with the next value can be followed for ever. -/
private lemma scale_step {d : ℕ} (u : Site d → ℕ) (A R0 : ℕ) (h0 : R0 ^ 2 ≤ u 0)
    (hbad : ∀ (j : ℕ) (x : Site d), (∀ i, (x i).natAbs ≤ A * (2 ^ j - 1) * R0 + j) →
      (2 ^ j * R0) ^ 2 ≤ u x →
      ∃ y ∈ nbox x (A * (2 ^ j * R0) + 1), 4 * (2 ^ j * R0) ^ 2 < u y) (j : ℕ) :
    ∃ x : Site d, (∀ i, (x i).natAbs ≤ A * (2 ^ j - 1) * R0 + j) ∧ (2 ^ j * R0) ^ 2 ≤ u x := by
  induction j with
  | zero => exact ⟨0, by simp, by simpa using h0⟩
  | succ j ih =>
    obtain ⟨x, hx, hux⟩ := ih
    obtain ⟨y, hy, huy⟩ := hbad j x hx hux
    refine ⟨y, fun i => ?_, ?_⟩
    · have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy i)
      have h2 := hx i
      have h3 : A * (2 ^ (j + 1) - 1) * R0 = A * (2 ^ j - 1) * R0 + A * (2 ^ j * R0) := by
        have : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + 2 ^ j := by
          have := Nat.one_le_two_pow (n := j)
          rw [pow_succ]
          omega
        rw [this]
        ring
      omega
    · have : (2 ^ (j + 1) * R0) ^ 2 = 4 * (2 ^ j * R0) ^ 2 := by ring
      omega

theorem Doubling_holds : Doubling := by
  intro d u hu A R0 hR0 h0
  by_contra hcon
  have hbox : ∀ (j : ℕ) (x : Site d), (∀ i, (x i).natAbs ≤ A * (2 ^ j - 1) * R0 + j) →
      x ∈ box d ((A + 1) * (2 ^ j * R0)) := by
    intro j x hx
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : A * (2 ^ j - 1) * R0 ≤ A * (2 ^ j * R0) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h2 : j ≤ 2 ^ j * R0 :=
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hR0)
    have h3 : (x i).natAbs ≤ (A + 1) * (2 ^ j * R0) := by
      rw [add_one_mul]
      exact (hx i).trans (Nat.add_le_add h1 h2)
    omega
  have hseq := scale_step u A R0 h0 fun j x hx hux => by
    by_contra h
    push Not at h
    exact hcon ⟨j, x, hbox j x hx, hux, h⟩
  obtain ⟨M, hM⟩ := (hu.image u).bddAbove
  obtain ⟨x, -, hux⟩ := hseq (M + 1)
  have hlt : M + 1 < (2 ^ (M + 1) * R0) ^ 2 :=
    Nat.lt_two_pow_self.trans_le ((Nat.le_mul_of_pos_right _ hR0).trans
      (Nat.le_self_pow two_ne_zero _))
  have hx0 : u x ≠ 0 := by omega
  have : u x ≤ M := hM ⟨x, hx0, rfl⟩
  omega

end ArwSpread
