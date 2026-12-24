/-
The heap numbers of the tree: the children of `n` are `2 n` and `2 n + 1`. Which vertices are
there, their sites, and what an update of one record leaves unchanged.
-/
import LongRange.Tree

namespace ArwLongrange.TreeVisits

open ArwLongrange

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

lemma log2_child {i c : ℕ} (hi : 1 ≤ i) (hc : c < 2) :
    Nat.log2 (2 * i + c) = Nat.log2 i + 1 := by
  rw [Nat.log2_def, ite_eq_left (by omega), show (2 * i + c) / 2 = i by omega]

lemma heapInd {C : ℕ → Prop} (h1 : C 1) (hs : ∀ i c, 1 ≤ i → c < 2 → C i → C (2 * i + c)) :
    ∀ i, 1 ≤ i → C i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hi1 : i = 1
    · exact hi1 ▸ h1
    have := hs (i / 2) (i % 2) (by omega) (by omega) (ih _ (by omega) (by omega))
    rwa [Nat.div_add_mod] at this

omit [AddCommGroup G] [DecidableEq G] in
lemma present_one (t : ℕ → TCell G) : Present t 1 := by
  have h0 : Nat.log2 1 = 0 := by decide
  exact ⟨le_rfl, fun k hk => by omega⟩

omit [AddCommGroup G] [DecidableEq G] in
lemma present_child (t : ℕ → TCell G) {v c : ℕ} (hv : 1 ≤ v) (hc : c < 2) :
    Present t (2 * v + c) ↔ Present t v ∧ c < ((t v).kids : ℕ) := by
  have e : ∀ k, (2 * v + c) / 2 ^ (k + 1) = v / 2 ^ k := fun k => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * v + c) / 2 = v by omega]
  have e0 : (2 * v + c) / 2 ^ 0 % 2 = c := by simp [Nat.add_mod, Nat.mod_eq_of_lt hc]
  have e1 : (2 * v + c) / 2 ^ (0 + 1) = v := by rw [e, pow_zero, Nat.div_one]
  unfold Present
  rw [log2_child hv hc]
  constructor
  · rintro ⟨-, H⟩
    refine ⟨⟨hv, fun k hk => ?_⟩, ?_⟩
    · have := H (k + 1) (by omega)
      rwa [e, e] at this
    · have := H 0 (by omega)
      rwa [e0, e1] at this
  · rintro ⟨⟨-, H⟩, Hc⟩
    refine ⟨by omega, fun k hk => ?_⟩
    cases k with
    | zero => rwa [e0, e1]
    | succ k => rw [e, e]; exact H k (by omega)

omit [DecidableEq G] in
lemma posOf_one (t : ℕ → TCell G) : posOf t 1 = 0 := by
  have h0 : Nat.log2 1 = 0 := by decide
  simp [posOf, h0]

omit [DecidableEq G] in
lemma posOf_child (t : ℕ → TCell G) {v c : ℕ} (hv : 1 ≤ v) (hc : c < 2) :
    posOf t (2 * v + c) = posOf t v + (t (2 * v + c)).step := by
  unfold posOf
  rw [log2_child hv hc, Finset.sum_range_succ', pow_zero, Nat.div_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * v + c) / 2 = v by omega]

omit [AddCommGroup G] [DecidableEq G] in
lemma present_congr {t t' : ℕ → TCell G} {i : ℕ} (e : ∀ u ≤ i / 2, t u = t' u) :
    Present t i ↔ Present t' i := by
  have e' : ∀ k, t (i / 2 ^ (k + 1)) = t' (i / 2 ^ (k + 1)) := by
    intro k
    refine e _ ?_
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_self _ _
  unfold Present
  simp only [e']

omit [AddCommGroup G] [DecidableEq G] in
/-- The records of the proper ancestors of `j` decide whether `j` is there. -/
lemma present_update (t : ℕ → TCell G) {m j : ℕ} (c : TCell G) (hj : j < 2 * m) :
    Present (Function.update t m c) j ↔ Present t j := by
  unfold Present
  refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
  have : j / 2 ^ (k + 1) ≤ j / 2 :=
    Nat.div_le_div_left (Nat.le_self_pow (Nat.succ_ne_zero k) 2) two_pos
  rw [Function.update_of_ne (by omega : j / 2 ^ (k + 1) ≠ m)]

omit [DecidableEq G] in
lemma posOf_update (t : ℕ → TCell G) {m j : ℕ} (c : TCell G) (hj : j < m) :
    posOf (Function.update t m c) j = posOf t j := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have := Nat.div_le_self j (2 ^ k)
  rw [Function.update_of_ne (by omega : j / 2 ^ k ≠ m)]

/-- The bit which is read at `m'` does not depend on the records from `m'` on. -/
lemma lastBitBack_update (h : ℕ) (t : ℕ → TCell G) {m m' : ℕ} (c : TCell G) (hm : m' ≤ m)
    (x : G) : lastBitBack h (Function.update t m c) m' x = lastBitBack h t m' x := by
  have e : ∀ j ∈ (List.range m').reverse,
      decide (Present (Function.update t m c) j ∧ posOf (Function.update t m c) j = x ∧
          Under (max 1 (m' / 2 ^ h)) j)
        = decide (Present t j ∧ posOf t j = x ∧ Under (max 1 (m' / 2 ^ h)) j) := by
    intro j hj
    have hj' : j < m := lt_of_lt_of_le (List.mem_range.1 (List.mem_reverse.1 hj)) hm
    exact decide_eq_decide.2 (by rw [present_update t c (by omega), posOf_update t c hj'])
  unfold lastBitBack
  have key : ∀ (p q : ℕ → Bool) (l : List ℕ), (∀ j ∈ l, p j = q j) → l.find? p = l.find? q := by
    intro p q l H
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.find?_cons, List.find?_cons, H a List.mem_cons_self,
        ih fun j hj => H j (List.mem_cons_of_mem _ hj)]
  rw [key _ _ _ e]
  cases hf : (List.range m').reverse.find?
      (fun j => decide (Present t j ∧ posOf t j = x ∧ Under (max 1 (m' / 2 ^ h)) j)) with
  | none => rfl
  | some j =>
    have hj : j < m' := List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hf))
    simp only [Option.map_some, Function.update_of_ne (by omega : j ≠ m)]

end ArwLongrange.TreeVisits
