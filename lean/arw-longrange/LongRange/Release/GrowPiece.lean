/-
`GrowPiece` (line 215 of the text, the grafting of a step onto a tree): a new label joined by a
step of `P` to an old one keeps the weight in its class.
-/
import LongRange.StageBRelease

namespace ArwLongrange
namespace StageB
namespace Release

section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ} {n : ℕ} {m : (Fin n → V) → ℝ}

omit [DecidableEq V] in
/-- A sum over tuples with one more label, split into the old tuple and the new site. -/
private lemma sum_grow (P : V → V → ℝ) (m : (Fin n → V) → ℝ) (i : Fin n)
    (Q : (Fin (n + 1) → V) → Prop) [DecidablePred Q] :
    ∑ x ∈ Finset.univ.filter Q, m (x ∘ Fin.castSucc) * P (x i.castSucc) (x (Fin.last n)) =
      ∑ y : Fin n → V, ∑ u : V, if Q (Fin.snoc y u) then m y * P (y i) u else 0 := by
  rw [Finset.sum_filter, ← (Fin.snocEquiv fun _ : Fin (n + 1) => V).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
  have hy : (Fin.snoc y u : Fin (n + 1) → V) ∘ Fin.castSucc = y := by
    funext k
    simp
  simp [Fin.snocEquiv, hy]

omit [DecidableEq V] in
/-- Conditions on old labels only: the new site sums out. -/
private lemma sum_old (hP : ∀ x, ∑ y, P x y = 1) (i : Fin n) (R : (Fin n → V) → Prop)
    [DecidablePred R] :
    (∑ y : Fin n → V, ∑ u : V, if R y then m y * P (y i) u else 0) =
      ∑ y ∈ Finset.univ.filter R, m y := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [← Finset.mul_sum, hP, mul_one]
  · exact Finset.sum_const_zero

/-- A condition on old labels and the new site at `w`. -/
private lemma sum_new (i : Fin n) (R : (Fin n → V) → Prop) [DecidablePred R] (w : V) :
    (∑ y : Fin n → V, ∑ u : V, if R y ∧ u = w then m y * P (y i) u else 0) =
      ∑ y ∈ Finset.univ.filter R, m y * P (y i) w := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : R y
  · simp [h]
  · simp [h]

end

/-- **A new label joined by a step** keeps the weight in its class (line 215). -/
theorem GrowPiece_holds : GrowPiece := by
  intro V _ _ _ P ε c hK hc n m a b e ha hb he hm i
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hb' : b ≤ a + c * b + c * ε ^ 2 * e := by
    have h1 : b ≤ c * b := le_mul_of_one_le_left hb hc
    have h2 : 0 ≤ c * ε ^ 2 * e := by positivity
    linarith
  have ha' : a ≤ a + c * b + c * ε ^ 2 * e := by
    have h1 : 0 ≤ c * b := mul_nonneg hc0 hb
    have h2 : 0 ≤ c * ε ^ 2 * e := by positivity
    linarith
  -- the new label second
  have hnew : ∀ (k : Fin n) (z w : V), z ≠ w →
      ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) → V => x k.castSucc = z ∧ x (Fin.last n) = w),
        m (x ∘ Fin.castSucc) * P (x i.castSucc) (x (Fin.last n)) ≤
      (a + c * b + c * ε ^ 2 * e) * P z w := by
    intro k z w hzw
    rw [sum_grow P m i]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [sum_new i (fun y => y k = z) w]
    by_cases hki : k = i
    · subst hki
      have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → V => y k = z), m y * P (y k) w =
          (∑ y ∈ Finset.univ.filter (fun y : Fin n → V => y k = z), m y) * P z w := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [(Finset.mem_filter.1 hy).2]
      rw [h1]
      exact mul_le_mul_of_nonneg_right ((hm.one k z).trans ha') (hK.nonneg _ _)
    · -- the sum over the site `u` of the label `i`
      have hterm : ∀ u : V,
          ∑ y ∈ (Finset.univ.filter (fun y : Fin n → V => y k = z)).filter (fun y => y i = u),
            m y * P (y i) w ≤
          (if u = z then a * P z w else 0) + b * (P z u * P u w) + e * (P z u ^ 2 * P u w) := by
        intro u
        have h1 : ∑ y ∈ (Finset.univ.filter (fun y : Fin n → V => y k = z)).filter
              (fun y => y i = u), m y * P (y i) w =
            (∑ y ∈ Finset.univ.filter (fun y : Fin n → V => y k = z ∧ y i = u), m y) * P u w := by
          rw [Finset.filter_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.1 hy).2.2]
        rw [h1]
        have hPu := hK.nonneg u w
        have hPz := hK.nonneg z u
        by_cases huz : u = z
        · subst huz
          have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → V => y k = u ∧ y i = u), m y ≤ a := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hm.nonneg y)
              (hm.one k u)
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact hy.1
          have h3 := mul_le_mul_of_nonneg_right h2 hPu
          have h4 : 0 ≤ b * (P u u * P u w) := mul_nonneg hb (mul_nonneg hPz hPu)
          have h5 : 0 ≤ e * (P u u ^ 2 * P u w) :=
            mul_nonneg he (mul_nonneg (sq_nonneg _) hPu)
          rw [ite_eq_left rfl]
          linarith
        · have h2 := mul_le_mul_of_nonneg_right (hm.two k i z u hki (Ne.symm huz)) hPu
          rw [ite_eq_right huz]
          linarith
      rw [← Finset.sum_fiberwise (Finset.univ.filter (fun y : Fin n → V => y k = z)) (fun y => y i)]
      refine (Finset.sum_le_sum fun u _ => hterm u).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ z,
        ite_eq_left (Finset.mem_univ z), ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (hK.conv z w hzw) hb
      have h2 := mul_le_mul_of_nonneg_left (hK.sq z w hzw) he
      linarith
  refine ⟨fun x => mul_nonneg (hm.nonneg _) (hK.nonneg _ _), fun j z => ?_, fun j l z w hjl hzw => ?_⟩
  · rw [sum_grow P m i]
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      have h1 := sum_new (P := P) (m := m) i (fun _ => True) z
      simp only [true_and, Finset.filter_true] at h1
      rw [h1, ← Finset.sum_fiberwise Finset.univ (fun y : Fin n → V => y i)]
      have h2 : ∀ u : V, ∑ y ∈ Finset.univ.filter (fun y : Fin n → V => y i = u),
          m y * P (y i) z ≤ a * P z u := by
        intro u
        have h3 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → V => y i = u), m y * P (y i) z =
            (∑ y ∈ Finset.univ.filter (fun y : Fin n → V => y i = u), m y) * P z u := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.1 hy).2, hK.symm]
        rw [h3]
        exact mul_le_mul_of_nonneg_right (hm.one i u) (hK.nonneg _ _)
      refine (Finset.sum_le_sum fun u _ => h2 u).trans ?_
      rw [← Finset.mul_sum, hK.sum, mul_one]
    | cast k =>
      simp only [Fin.snoc_castSucc]
      rw [sum_old hK.sum i (fun y => y k = z)]
      exact hm.one k z
  · have hsq : 0 ≤ e * P z w ^ 2 := mul_nonneg he (sq_nonneg _)
    induction j using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => exact absurd rfl hjl
      | cast l =>
        have h := hnew l w z (Ne.symm hzw)
        rw [hK.symm w z] at h
        simp only [and_comm (a := _ = z)]
        linarith
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        have h := hnew k z w hzw
        linarith
      | cast l =>
        have hkl : k ≠ l := fun h => hjl (by rw [h])
        rw [sum_grow P m i]
        simp only [Fin.snoc_castSucc]
        rw [sum_old hK.sum i (fun y => y k = z ∧ y l = w)]
        have h1 := hm.two k l z w hkl hzw
        have h2 := mul_le_mul_of_nonneg_right hb' (hK.nonneg z w)
        linarith

end Release
end StageB
end ArwLongrange
