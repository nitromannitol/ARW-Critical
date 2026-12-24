/-
Facts on the classes of weights `Slots` of the release expansion, used by the rows which bound the
release step and the coefficient measure: monotonicity and linearity of a class, a new label which
copies an old one, and the number of terms covered by one tuple.
-/
import LongRange.StageBRelease

namespace ArwLongrange
namespace StageB
namespace Release

/-- A class may be enlarged. -/
theorem slots_mono (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (n : ℕ)
    (m : (Fin n → V) → ℝ) (a b e a' b' e' : ℝ) (hP : ∀ x y, 0 ≤ P x y) (h : Slots P a b e m)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') : Slots P a' b' e' m :=
  ⟨h.nonneg, fun i z => (h.one i z).trans ha, fun i k z w hik hzw =>
    (h.two i k z w hik hzw).trans (add_le_add (mul_le_mul_of_nonneg_right hb (hP z w))
      (mul_le_mul_of_nonneg_right he (sq_nonneg _)))⟩

/-- A nonnegative multiple of a weight. -/
theorem slots_scale (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (n : ℕ)
    (m : (Fin n → V) → ℝ) (a b e t : ℝ) (ht : 0 ≤ t) (h : Slots P a b e m) :
    Slots P (t * a) (t * b) (t * e) (fun x => t * m x) := by
  refine ⟨fun x => mul_nonneg ht (h.nonneg x), fun i z => ?_, fun i k z w hik hzw => ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.one i z) ht
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h.two i k z w hik hzw) ht).trans_eq ?_
    ring

/-- A sum of weights of one class. -/
theorem slots_sum (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (n : ℕ) (ι : Type)
    [Fintype ι] (m : ι → (Fin n → V) → ℝ) (a b e : ℝ) (h : ∀ i, Slots P a b e (m i)) :
    Slots P (Fintype.card ι * a) (Fintype.card ι * b) (Fintype.card ι * e)
      (fun x => ∑ i, m i x) := by
  refine ⟨fun x => Finset.sum_nonneg fun i _ => (h i).nonneg x, fun j z => ?_,
    fun j k z w hjk hzw => ?_⟩
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => (h i).one j z).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => (h i).two j k z w hjk hzw).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- A sum over tuples whose last label is at the site of label `i`. -/
private lemma sum_copy {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (m : (Fin n → V) → ℝ)
    (i : Fin n) (Q : (Fin (n + 1) → V) → Prop) [DecidablePred Q] :
    ∑ x ∈ Finset.univ.filter Q,
        m (x ∘ Fin.castSucc) * (if x (Fin.last n) = x i.castSucc then 1 else 0) =
      ∑ y : Fin n → V, if Q (Fin.snoc y (y i)) then m y else 0 := by
  rw [Finset.sum_filter, ← (Fin.snocEquiv fun _ : Fin (n + 1) => V).sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (y i)]
  · simp [Fin.snocEquiv, Fin.snoc_comp_castSucc]
  · intro v _ hv
    simp [Fin.snocEquiv, hv]
  · simp

/-- **A new label which copies an old one** stays in the class. -/
theorem slots_copy (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (n : ℕ)
    (m : (Fin n → V) → ℝ) (a b e : ℝ) (hP : ∀ x y, 0 ≤ P x y) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : Slots P a b e m) (i : Fin n) :
    Slots P a b e (fun x : Fin (n + 1) → V => m (x ∘ Fin.castSucc) *
      (if x (Fin.last n) = x i.castSucc then 1 else 0)) := by
  -- the label of the old tuple which label `j` reads
  let old : Fin (n + 1) → Fin n := Fin.lastCases i id
  have hread : ∀ (y : Fin n → V) (j : Fin (n + 1)),
      (Fin.snoc y (y i) : Fin (n + 1) → V) j = y (old j) := by
    intro y j
    induction j using Fin.lastCases with
    | last => simp [old]
    | cast j => simp [old]
  refine ⟨fun x => mul_nonneg (h.nonneg _) (by split <;> norm_num), fun j z => ?_,
    fun j k z w hjk hzw => ?_⟩
  · rw [sum_copy]
    simp only [hread]
    rw [← Finset.sum_filter]
    exact h.one (old j) z
  · rw [sum_copy]
    simp only [hread]
    rw [← Finset.sum_filter]
    by_cases hold : old j = old k
    · rw [Finset.sum_eq_zero fun y hy => ?_]
      · exact add_nonneg (mul_nonneg hb (hP _ _)) (mul_nonneg he (sq_nonneg _))
      · obtain ⟨hz, hw⟩ := (Finset.mem_filter.1 hy).2
        rw [hold] at hz
        exact absurd (hz.symm.trans hw) hzw
    · exact h.two (old j) (old k) z w hold hzw

/-- At most `8 ^ n` terms have all their sites in one tuple of `n` labels. -/
theorem card_terms_covered (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (x : Fin n → V) :
    (Finset.univ.filter (fun τ : Term V => sites τ ⊆ Finset.univ.image x)).card ≤ 8 ^ n := by
  set S : Finset V := Finset.univ.image x with hS
  have hcard : S.card ≤ n := Finset.card_image_le.trans_eq (by simp)
  have hsub : Finset.univ.filter (fun τ : Term V => sites τ ⊆ S) ⊆
      S.powerset ×ˢ (S.powerset ×ˢ S.powerset) := by
    intro τ hτ
    have h : τ.1 ∪ τ.2.1 ∪ τ.2.2 ⊆ S := (Finset.mem_filter.1 hτ).2
    simp only [Finset.union_subset_iff] at h
    simp [Finset.mem_product, h.1.1, h.1.2, h.2]
  calc _ ≤ (S.powerset ×ˢ (S.powerset ×ˢ S.powerset)).card := Finset.card_le_card hsub
    _ = (2 ^ S.card) ^ 3 := by
        rw [Finset.card_product, Finset.card_product, Finset.card_powerset]
        ring
    _ ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hcard) 3
    _ = 8 ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num

end Release
end StageB
end ArwLongrange
