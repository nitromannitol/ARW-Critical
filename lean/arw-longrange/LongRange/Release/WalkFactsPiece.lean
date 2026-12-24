/-
Facts on the powers of the step law (lines 97 and 99): the `n`-step probabilities are a symmetric
stochastic matrix, their atoms are at most `ε`, `c ε^2` and `c ε^3` after one, two and three steps,
off the diagonal they are at most a constant times one step, and the squares of one step add to at
most `2 c ε^2`.
-/
import LongRange.StageBReleaseWalk

namespace ArwLongrange
namespace StageB
namespace Release

section Powers

variable {V : Type} [Fintype V] [DecidableEq V] (P : V → V → ℝ)

lemma walkPow_zero (x y : V) : walkPow P 0 x y = if x = y then 1 else 0 := by
  simp [walkPow, Matrix.one_apply]

lemma walkPow_one (x y : V) : walkPow P 1 x y = P x y := by
  simp [walkPow]

lemma walkPow_add (a b : ℕ) (x y : V) :
    walkPow P (a + b) x y = ∑ z, walkPow P a x z * walkPow P b z y := by
  simp [walkPow, pow_add, Matrix.mul_apply]

lemma walkPow_succ (n : ℕ) (x y : V) :
    walkPow P (n + 1) x y = ∑ z, walkPow P n x z * P z y := by
  simp only [walkPow_add P n 1, walkPow_one]

variable {P}

lemma walkPow_nonneg (h0 : ∀ x y, 0 ≤ P x y) (n : ℕ) (x y : V) : 0 ≤ walkPow P n x y := by
  induction n generalizing y with
  | zero => rw [walkPow_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [walkPow_succ]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih z) (h0 z y)

lemma sum_walkPow (h1 : ∀ x, ∑ y, P x y = 1) (n : ℕ) (x : V) : ∑ y, walkPow P n x y = 1 := by
  induction n with
  | zero => simp [walkPow_zero]
  | succ n ih =>
    simp only [walkPow_succ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1, mul_one]
    exact ih

lemma walkPow_symm (hs : ∀ x y, P x y = P y x) (n : ℕ) (x y : V) :
    walkPow P n x y = walkPow P n y x := by
  have h : (Matrix.of P).IsSymm := Matrix.IsSymm.ext fun i j => hs j i
  exact (h.pow n).apply y x

/-- A bound on the last `k` steps is a bound on `m + k` steps. -/
lemma walkPow_add_le (h0 : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1) {k : ℕ} {y : V} {M : ℝ}
    (hM : ∀ z, walkPow P k z y ≤ M) (m : ℕ) (x : V) : walkPow P (m + k) x y ≤ M := by
  rw [walkPow_add]
  calc ∑ z, walkPow P m x z * walkPow P k z y ≤ ∑ z, walkPow P m x z * M :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hM z) (walkPow_nonneg h0 m x z)
    _ = M := by rw [← Finset.sum_mul, sum_walkPow h1, one_mul]

end Powers

theorem WalkBasic_holds : WalkBasic := by
  intro V _ _ _ P ε c h
  exact ⟨walkPow_nonneg h.nonneg, sum_walkPow h.sum, walkPow_symm h.symm,
    fun a b x y => (walkPow_add P a b x y).symm, walkPow_one P⟩

theorem WalkAtom_holds : WalkAtom := by
  intro V _ _ _ P ε c h n hn x y
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine walkPow_add_le h.nonneg h.sum (fun z => ?_) m x
  rw [walkPow_one]
  exact h.le z y

theorem WalkSupTwo_holds : WalkSupTwo := by
  intro V _ _ _ P ε c h n hn x y
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine walkPow_add_le h.nonneg h.sum (fun z => ?_) m x
  simp only [walkPow_succ P 1, walkPow_one]
  exact h.sup z y

theorem WalkSupThree_holds : WalkSupThree := by
  intro V _ _ _ P ε c h h3 n hn x y
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine walkPow_add_le h.nonneg h.sum (fun z => ?_) m x
  simp only [walkPow_succ P 2, walkPow_succ P 1, walkPow_one, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact h3 z y

theorem WalkOff_holds : WalkOff := by
  intro V _ _ _ P ε c h hc n x y hxy
  induction n generalizing y with
  | zero => simpa [walkPow_zero, hxy] using h.nonneg x y
  | succ n ih =>
    have hA : (1 : ℝ) ≤ (1 + c) ^ n := one_le_pow₀ (by linarith)
    have hterm : ∀ z, walkPow P n x z * P z y ≤
        (if z = x then P x y else 0) + (1 + c) ^ n * (P x z * P z y) := by
      intro z
      by_cases hz : z = x
      · subst hz
        have h1 : walkPow P n z z ≤ 1 := by
          rw [← sum_walkPow h.sum n z]
          exact Finset.single_le_sum (fun w _ => walkPow_nonneg h.nonneg n z w)
            (Finset.mem_univ z)
        simpa [h.diag] using mul_le_of_le_one_left (h.nonneg z y) h1
      · rw [ite_eq_right hz, zero_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih z (Ne.symm hz)) (h.nonneg z y)
    calc walkPow P (n + 1) x y = ∑ z, walkPow P n x z * P z y := walkPow_succ P n x y
      _ ≤ ∑ z, ((if z = x then P x y else 0) + (1 + c) ^ n * (P x z * P z y)) :=
          Finset.sum_le_sum fun z _ => hterm z
      _ = P x y + (1 + c) ^ n * ∑ z, P x z * P z y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
      _ ≤ P x y + (1 + c) ^ n * (c * P x y) := by
          gcongr
          exact h.conv x y hxy
      _ ≤ (1 + c) ^ (n + 1) * P x y := by
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right hA (h.nonneg x y)]

theorem WalkSqSum_holds : WalkSqSum := by
  intro V _ _ _ P ε c h hc x
  have h2 : ∑ y, P x y ^ 2 ≤ c * ε ^ 2 := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) (h.sup x x)
    rw [sq, h.symm y x]
  nlinarith [mul_nonneg (zero_le_one.trans hc) (sq_nonneg ε)]

theorem WalkFactsPiece_holds : WalkFactsPiece :=
  ⟨WalkBasic_holds, WalkAtom_holds, WalkSupTwo_holds, WalkSupThree_holds, WalkOff_holds,
    WalkSqSum_holds⟩

end Release
end StageB
end ArwLongrange
