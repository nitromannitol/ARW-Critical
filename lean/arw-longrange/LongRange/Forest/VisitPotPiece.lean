/-
One visit and a pair potential: the potential gains the terms of the new vertex with its earlier
partners, so it does not decrease, and in mean over the step it grows by at most `B` per partner.
-/
import LongRange.StageBForest
import LongRange.Tree.Heap
import LongRange.Tree.Visits

namespace ArwLongrange
namespace Forest

open TreeVisits

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

namespace VisitPot

/-- The weights of one visit are nonnegative and sum to one. -/
lemma emitSum_bounds {s p : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (a : Bool) {g : Bool → Fin 3 → ℝ} {c d : ℝ} (h : ∀ b k, c ≤ g b k ∧ g b k ≤ d) :
    c ≤ emitSum s p a g ∧ emitSum s p a g ≤ d := by
  have w : ∀ (b : Bool) (k : Fin 3),
      0 ≤ bern (s : ℝ) b * binw p (1 + a.toNat - b.toNat) k := by
    intro b k
    have h1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 hp.2
    have h2 : (0 : ℝ) ≤ 1 - s := sub_nonneg.2 hs.2
    refine mul_nonneg ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
      (pow_nonneg h1 _))
    cases b
    · exact h2
    · exact hs.1
  have mono : ∀ g₁ g₂ : Bool → Fin 3 → ℝ, (∀ b k, g₁ b k ≤ g₂ b k) →
      emitSum s p a g₁ ≤ emitSum s p a g₂ := fun g₁ g₂ h =>
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (h b k) (w b k)
  constructor
  · exact (emitSum_const (𝕜 := ℝ) s p a c).symm.le.trans (mono _ _ fun b k => (h b k).1)
  · exact (mono _ _ fun b k => (h b k).2).trans (emitSum_const (𝕜 := ℝ) s p a d).le

lemma oldSum_bounds {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (o : Option Bool)
    {g : Bool → Bool → ℝ} {c d : ℝ} (h : ∀ a n, c ≤ g a n ∧ g a n ≤ d) :
    c ≤ oldSum r o g ∧ oldSum r o g ≤ d := by
  cases o with
  | some a => exact h a false
  | none =>
    have h1 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
    simp only [oldSum]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (h true true).1 hr.1,
        mul_le_mul_of_nonneg_left (h false true).1 h1]
    · nlinarith [mul_le_mul_of_nonneg_left (h true true).2 hr.1,
        mul_le_mul_of_nonneg_left (h false true).2 h1]

omit [Fintype G] in
lemma posOf_new (T : ℕ → TCell G) {m : ℕ} (hm : 2 ≤ m) (c : TCell G) :
    posOf (Function.update T m c) m = posOf T (m / 2) + c.step := by
  have _ := ‹DecidableEq G›
  have e : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  have h := posOf_child (Function.update T m c) (v := m / 2) (c := m % 2) (by omega)
    (Nat.mod_lt _ two_pos)
  rw [e, Function.update_self, posOf_update T c (by omega : m / 2 < m)] at h
  exact h

omit [Fintype G] in
/-- The potential after the record of `m` is written. -/
lemma pot_update {m n : ℕ} (κ : G → ℝ) (R : ℕ → ℕ → Prop) [DecidableRel R] (T : ℕ → TCell G)
    (hT : ∀ i, m ≤ i → T i = blank) (hm : 2 ≤ m) (hmn : m < n) (hpm : Present T m)
    (c : TCell G) :
    pot κ R n (Function.update T m c) = pot κ R n T +
      if c.new = true then
        ∑ j ∈ (newV m T).filter (R m), κ (posOf T (m / 2) - posOf T j + c.step) else 0 := by
  set T' := Function.update T m c with hT'
  have old : ∀ i < m, (Present T' i ∧ (T' i).new = true) ↔ (Present T i ∧ (T i).new = true) := by
    intro i hi
    rw [present_update T c (by omega : i < 2 * m), hT', Function.update_of_ne hi.ne]
  have hbl : ∀ i, m ≤ i → (T i).new = false := fun i hi => by rw [hT i hi]; rfl
  have hlow : ∀ k ≤ m, newV k T' = newV k T := by
    intro k hk
    refine Finset.filter_congr fun i hi => ?_
    exact old i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)
  have hmem : ∀ i ∈ newV m T, i < m := fun i hi =>
    Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  have hn : newV n T = newV m T := by
    ext i
    simp only [newV, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => ⟨lt_of_not_ge fun hi => ?_, h.2⟩, fun h => ⟨h.1.trans hmn, h.2⟩⟩
    rw [hbl i hi] at h
    exact Bool.false_ne_true h.2.2
  have hn' : newV n T' = if c.new = true then insert m (newV m T) else newV m T := by
    ext i
    have key : i ∈ newV n T' ↔ i ∈ newV m T ∨ (i = m ∧ c.new = true) := by
      simp only [newV, Finset.mem_filter, Finset.mem_range]
      rcases lt_trichotomy i m with hi | rfl | hi
      · rw [old i hi]
        simp [hi, hi.ne, hi.trans hmn]
      · rw [present_update T c (by omega : i < 2 * i), hT', Function.update_self]
        simp [hmn, hpm]
      · rw [hT', Function.update_of_ne hi.ne', hbl i hi.le]
        simp [hi.ne', not_lt_of_gt hi]
    rw [key]
    split_ifs with h
    · rw [Finset.mem_insert, or_comm]
      simp [h]
    · simp [h]
  have same : ∑ i ∈ newV m T, ∑ j ∈ newV i T', (if R i j then κ (posOf T' i - posOf T' j) else 0)
      = pot κ R n T := by
    unfold pot
    rw [hn]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hmem i hi
    rw [hlow i hi'.le]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < i := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    rw [hT', posOf_update T c hi', posOf_update T c (hj'.trans hi')]
  unfold pot at same ⊢
  rw [hn']
  split_ifs with h
  · have hnm : m ∉ newV m T := fun h => lt_irrefl m (hmem m h)
    rw [Finset.sum_insert hnm, same, add_comm, hlow m le_rfl, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hT', posOf_new T hm c, posOf_update T c (hmem j hj), add_sub_right_comm]
  · rw [add_zero]
    exact same

end VisitPot

open VisitPot in
theorem VisitPotPiece_holds : VisitPotPiece := by
  intro G _ _ _ P ε Cw s r p hstep hpr H m n κ R _ B T hκ hB hT hm hmn
  obtain ⟨hP0, -, -, hP1, -⟩ := hstep
  obtain ⟨hs, hr, hp⟩ := hpr
  have hB0 : 0 ≤ B :=
    (Finset.sum_nonneg fun y _ => mul_nonneg (hP0 y) (hκ (0 + y))).trans (hB 0)
  set F := (newV m T).filter (R m) with hF
  unfold visitBack
  split_ifs with hpm
  swap
  · exact ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hB0)⟩
  rw [tsum_fintype]
  set D : G → ℝ := fun x => ∑ j ∈ F, κ (posOf T (m / 2) - posOf T j + x) with hD
  have hD0 : ∀ x, 0 ≤ D x := fun x => Finset.sum_nonneg fun j _ => hκ _
  have inner : ∀ x, pot κ R n T ≤ (oldSum r (lastBitBack H T m (posOf T (m / 2) + x)) fun a k' =>
        emitSum s p a fun b k => pot κ R n (Function.update T m ⟨x, b, k', k⟩)) ∧
      (oldSum r (lastBitBack H T m (posOf T (m / 2) + x)) fun a k' =>
        emitSum s p a fun b k => pot κ R n (Function.update T m ⟨x, b, k', k⟩))
          ≤ pot κ R n T + D x := by
    intro x
    refine oldSum_bounds hr _ fun a k' => emitSum_bounds hs hp a fun b k => ?_
    rw [pot_update κ R T hT hm hmn hpm]
    change _ ≤ _ + (if k' = true then D x else 0) ∧ _ + (if k' = true then D x else 0) ≤ _
    split_ifs
    · exact ⟨le_add_of_nonneg_right (hD0 x), le_rfl⟩
    · exact ⟨(add_zero _).symm.le, by linarith [hD0 x]⟩
  have hsum : ∀ c : ℝ, ∑ x, P x * c = c := fun c => by rw [← Finset.sum_mul, hP1, one_mul]
  have hco : ∀ x, ((P x : ℝ) : ℝ) = P x := fun _ => rfl
  constructor
  · refine (hsum _).symm.le.trans (Finset.sum_le_sum fun x _ => ?_)
    exact mul_le_mul_of_nonneg_left (inner x).1 (hP0 x)
  · refine (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (inner x).2 (hP0 x)).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, hsum, add_le_add_iff_left]
    calc ∑ x, P x * D x = ∑ j ∈ F, ∑ x, P x * κ (posOf T (m / 2) - posOf T j + x) := by
          simp only [hD, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _j ∈ F, B := Finset.sum_le_sum fun j _ => hB _
      _ = (F.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

end Forest
end ArwLongrange
