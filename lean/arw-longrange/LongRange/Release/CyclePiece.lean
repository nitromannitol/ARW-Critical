/-
The weight of a closed path of `n + 2` steps (lines 217-221): with one label at a given site it has
mass at most `c ε^2`, and with two labels at two given distinct sites at most `C ε^2 P + P^2`, where
`C = c (1 + c)^(n + 2)`.
-/
import LongRange.Release.WalkFactsPiece

namespace ArwLongrange
namespace StageB
namespace Release

namespace ClosedPath

variable {V : Type} [Fintype V] [DecidableEq V] (P : V → V → ℝ)

/-- The weight of an open path of `n` steps. -/
def lineWt (n : ℕ) (x : Fin (n + 1) → V) : ℝ := ∏ k : Fin n, P (x k.castSucc) (x k.succ)

omit [Fintype V] [DecidableEq V] in
lemma lineWt_snoc (n : ℕ) (x : Fin (n + 1) → V) (y : V) :
    lineWt P (n + 1) (Fin.snoc (α := fun _ => V) x y)
      = lineWt P n x * P (x (Fin.last n)) y := by
  unfold lineWt
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

omit [DecidableEq V] in
lemma sum_snoc (n : ℕ) (f : (Fin (n + 1) → V) → ℝ) :
    ∑ x, f x = ∑ x : Fin n → V, ∑ y, f (Fin.snoc (α := fun _ => V) x y) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => V).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- One more step at the end of an open path, under a condition on the earlier sites. -/
lemma sum_step (n : ℕ) (E : (Fin (n + 1) → V) → Prop) [DecidablePred E] (u : V) :
    (∑ x : Fin (n + 2) → V,
        if E (Fin.init x) ∧ x (Fin.last (n + 1)) = u then lineWt P (n + 1) x else 0)
      = ∑ w, (∑ x : Fin (n + 1) → V,
          if E x ∧ x (Fin.last n) = w then lineWt P n x else 0) * P w u := by
  have hl : (∑ x : Fin (n + 2) → V,
        if E (Fin.init x) ∧ x (Fin.last (n + 1)) = u then lineWt P (n + 1) x else 0)
      = ∑ x : Fin (n + 1) → V, if E x then lineWt P n x * P (x (Fin.last n)) u else 0 := by
    rw [sum_snoc]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.init_snoc, Fin.snoc_last, lineWt_snoc, ite_and]
    split_ifs <;> simp
  rw [hl]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_and, ite_mul, zero_mul]
  split_ifs <;> simp

lemma sum_line (n : ℕ) (z w : V) :
    (∑ x : Fin (n + 1) → V, if x 0 = z ∧ x (Fin.last n) = w then lineWt P n x else 0)
      = walkPow P n z w := by
  induction n generalizing w with
  | zero =>
    rw [walkPow_zero, ← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    simp [lineWt, ite_and]
  | succ n ih =>
    refine (sum_step P n (fun x => x 0 = z) w).trans ?_
    rw [walkPow_succ]
    exact Finset.sum_congr rfl fun v _ => by rw [ih]

/-- An open path with a marked site after `a` steps. -/
lemma sum_mark (a b N : ℕ) (h : a + b = N) (ha : a < N + 1) (z w u : V) :
    (∑ x : Fin (N + 1) → V,
        if x 0 = z ∧ x ⟨a, ha⟩ = w ∧ x (Fin.last N) = u then lineWt P N x else 0)
      = walkPow P a z w * walkPow P b w u := by
  subst h
  induction b generalizing u with
  | zero =>
    have hm : (⟨a, ha⟩ : Fin (a + 0 + 1)) = Fin.last (a + 0) := rfl
    rw [walkPow_zero]
    by_cases hwu : w = u
    · subst hwu
      simp only [hm, and_self, ite_true, mul_one]
      exact sum_line P a z w
    · rw [ite_eq_right hwu, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => hwu ?_
      rw [← hx.2.1, hm, hx.2.2]
  | succ b ih =>
    have key := sum_step P (a + b) (fun x => x 0 = z ∧ x ⟨a, by omega⟩ = w) u
    simp only [and_assoc] at key
    refine key.trans ?_
    rw [walkPow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih v (by omega), mul_assoc]

omit [Fintype V] [DecidableEq V] in
/-- A closed path is an open path which ends where it starts. -/
lemma cyc_eq_line (n : ℕ) (x : Fin (n + 2) → V) :
    (∏ k, P (x k) (x (k + 1))) = lineWt P (n + 2) (Fin.snoc (α := fun _ => V) x (x 0)) := by
  unfold lineWt
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.snoc_castSucc]
  congr 1
  induction k using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.last_add_one]
  | cast j => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ]

/-- A closed path with its start and the site after `m` steps given. -/
lemma sum_fromZero (n : ℕ) (m : Fin (n + 2)) (z w : V) :
    (∑ x : Fin (n + 2) → V, if x 0 = z ∧ x m = w then ∏ k, P (x k) (x (k + 1)) else 0)
      = walkPow P (m : ℕ) z w * walkPow P (n + 2 - (m : ℕ)) w z := by
  have hm := m.isLt
  rw [← sum_mark P (m : ℕ) (n + 2 - (m : ℕ)) (n + 2) (by omega) (by omega) z w z,
    sum_snoc (n + 2)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h0 : ∀ y, Fin.snoc (α := fun _ => V) x y 0 = x 0 := fun y =>
    Fin.snoc_castSucc (α := fun _ => V) y x 0
  have h1 : ∀ y, Fin.snoc (α := fun _ => V) x y ⟨(m : ℕ), by omega⟩ = x m := fun y =>
    Fin.snoc_castSucc (α := fun _ => V) y x m
  simp only [h0, h1, Fin.snoc_last, ← and_assoc]
  rw [Finset.sum_eq_single z (fun y _ hy => ite_eq_right fun h => hy h.2)
    (fun h => absurd (Finset.mem_univ z) h)]
  simp only [and_true]
  split_ifs with h
  · rw [cyc_eq_line, h.1]
  · rfl

omit [Fintype V] [DecidableEq V] in
lemma cyc_rot (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 2) → V) :
    (∏ k, P (x (k + i)) (x (k + 1 + i))) = ∏ k, P (x k) (x (k + 1)) :=
  Fintype.prod_equiv (Equiv.addRight i) _ _ fun k => by
    simp only [Equiv.coe_addRight, add_right_comm]

/-- The labels of a closed path can be turned so that the first one is at zero. -/
lemma sum_move (n : ℕ) (i j : Fin (n + 2)) (z w : V) :
    (∑ x : Fin (n + 2) → V, if x i = z ∧ x j = w then ∏ k, P (x k) (x (k + 1)) else 0)
      = ∑ x : Fin (n + 2) → V,
          if x 0 = z ∧ x (j - i) = w then ∏ k, P (x k) (x (k + 1)) else 0 := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.addRight i).symm (Equiv.refl V)) _ _
    fun x => ?_
  have h : (Equiv.arrowCongr (Equiv.addRight i).symm (Equiv.refl V)) x = fun k => x (k + i) := rfl
  simp only [h, zero_add, sub_add_cancel, cyc_rot P n i x]

/-- The product of the two arcs between two distinct sites. -/
lemma arcs_le [AddCommGroup V] {ε c : ℝ} (hK : Kernel P ε c) (hc : 1 ≤ c) (n a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = n + 2) (z w : V) (hzw : z ≠ w) :
    walkPow P a z w * walkPow P b w z
      ≤ c * (1 + c) ^ (n + 2) * ε ^ 2 * P z w + 1 * P z w ^ 2 := by
  have h0 := walkPow_nonneg (P := P) hK.nonneg
  have hP := hK.nonneg z w
  have hc0 : (0 : ℝ) ≤ c := zero_le_one.trans hc
  have hA : (0 : ℝ) ≤ c * (1 + c) ^ (n + 2) * ε ^ 2 * P z w :=
    mul_nonneg (mul_nonneg (mul_nonneg hc0 (pow_nonneg (by linarith) _)) (sq_nonneg ε)) hP
  have long : ∀ s l : ℕ, s ≤ n + 2 → 2 ≤ l → ∀ x y : V, x ≠ y → P x y = P z w →
      ∀ u v : V, walkPow P s x y * walkPow P l u v
        ≤ c * (1 + c) ^ (n + 2) * ε ^ 2 * P z w := by
    intro s l hs hl x y hxy he u v
    have h1 : walkPow P s x y ≤ (1 + c) ^ (n + 2) * P z w := by
      refine (WalkOff_holds V P ε c hK hc s x y hxy).trans ?_
      rw [he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hs) hP
    have h2 : walkPow P l u v ≤ c * ε ^ 2 := WalkSupTwo_holds V P ε c hK l hl u v
    calc walkPow P s x y * walkPow P l u v
        ≤ ((1 + c) ^ (n + 2) * P z w) * (c * ε ^ 2) :=
          mul_le_mul h1 h2 (h0 _ _ _) (mul_nonneg (pow_nonneg (by linarith) _) hP)
      _ = c * (1 + c) ^ (n + 2) * ε ^ 2 * P z w := by ring
  by_cases hb2 : 2 ≤ b
  · have := long a b (by omega) hb2 z w hzw rfl w z
    nlinarith [sq_nonneg (P z w)]
  by_cases ha2 : 2 ≤ a
  · have := long b a (by omega) ha2 w z hzw.symm (hK.symm w z) z w
    rw [mul_comm]
    nlinarith [sq_nonneg (P z w)]
  obtain rfl : a = 1 := by omega
  obtain rfl : b = 1 := by omega
  rw [walkPow_one, walkPow_one, hK.symm w z, ← sq, one_mul]
  linarith

end ClosedPath

open ClosedPath in
theorem CyclePiece_holds : CyclePiece := by
  intro c hc n
  have hc0 : (0 : ℝ) < c := zero_lt_one.trans_le hc
  refine ⟨c * (1 + c) ^ (n + 2), mul_pos hc0 (pow_pos (by linarith) _), ?_⟩
  intro V _ _ _ P ε hK
  refine ⟨fun x => Finset.prod_nonneg fun k _ => hK.nonneg _ _, ?_, ?_⟩
  · intro i z
    have h : (∑ x ∈ Finset.univ.filter (fun x : Fin (n + 2) → V => x i = z),
          ∏ k, P (x k) (x (k + 1))) = walkPow P (n + 2) z z := by
      have hm := sum_move P n i i z z
      simp only [and_self, sub_self] at hm
      have h0 := sum_fromZero P n 0 z z
      simp only [and_self, Fin.val_zero, walkPow_zero, ite_true, one_mul,
        Nat.sub_zero] at h0
      rw [Finset.sum_filter, hm, h0]
    rw [h]
    exact WalkSupTwo_holds V P ε c hK (n + 2) (by omega) z z
  · intro i k z w hik hzw
    have hm : ((k - i : Fin (n + 2)) : ℕ) ≠ 0 := by
      rw [Ne, Fin.val_eq_zero_iff, sub_eq_zero]
      exact hik.symm
    have hlt := (k - i).isLt
    rw [Finset.sum_filter, sum_move, sum_fromZero]
    exact arcs_le P hK hc n _ _ (by omega) (by omega) (by omega) z w hzw

end Release
end StageB
end ArwLongrange
