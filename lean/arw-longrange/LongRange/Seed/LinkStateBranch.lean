/-
Below the first new depth a branch at the root of the tree is visited as a tree of its own
(l.105 and l.146).
-/
import LongRange.Tree.Visits
import LongRange.Tree.RealOps

open ArwLongrange.TreeVisits

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {s r p : ℝ}
  {L : (ℕ → TCell G) → ℕ → G → Option Bool}

/-! ### Factors and sums -/

omit [DecidableEq G] in
/-- A factor which no visited cell changes comes out of the visits. -/
lemma visitsW_factor (l : List ℕ) {c g : (ℕ → TCell G) → ℝ}
    (hc : ∀ T, ∀ m ∈ l, ∀ x, c (Function.update T m x) = c T) (t : ℕ → TCell G) :
    visitsW L P s r p l (fun T => c T * g T) t = c t * visitsW L P s r p l g t := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    have ih := ih fun T a ha x => hc T a (List.mem_cons_of_mem _ ha) x
    simp only [visitsW, visitW]
    split_ifs
    · rw [← tsum_mul_left]
      refine tsum_congr fun x => ?_
      simp only [ih, hc t m (by simp), oldSum, emitSum]
      split
      · simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      · simp only [Fintype.sum_bool, Fin.sum_univ_three]
        ring
    · exact ih t

lemma visitsW_add (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (l : List ℕ) {f g : (ℕ → TCell G) → ℝ}
    (hf : IsBdd f) (hg : IsBdd g) (t : ℕ → TCell G) :
    visitsW L P s r p l (fun T => f T + g T) t
      = visitsW L P s r p l f t + visitsW L P s r p l g t := by
  have key := visitsW_sum (L := L) (s := s) (r := r) (p := p) hP0 hP (Finset.univ : Finset Bool)
    (g := fun b => if b then f else g)
    (fun b _ => by cases b <;> simpa) l
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at key
  exact congrFun key t

/-! ### The heap numbers below a vertex -/

lemma log2_sub {v i : ℕ} (hv : 1 ≤ v) (hi : 1 ≤ i) :
    Nat.log2 (sub v i) = Nat.log2 v + Nat.log2 i := by
  have a1 := mul_le_sub hv hi
  have a2 := sub_lt_mul (v := v) (i := i) hv
  have a3 : 2 ^ Nat.log2 v ≤ v := Nat.log2_self_le (by omega)
  have a4 : v < 2 ^ (Nat.log2 v + 1) := Nat.lt_log2_self
  refine log2_of_mem ?_ ?_
  · rw [pow_add]
    exact (Nat.mul_le_mul_right _ a3).trans a1
  · rw [add_right_comm, pow_add]
    exact a2.trans_le (Nat.mul_le_mul_right _ a4)

lemma sub_div_pow {v i k : ℕ} (hk : k ≤ Nat.log2 i) : sub v i / 2 ^ k = sub v (i / 2 ^ k) := by
  have e : (v - 1) * 2 ^ Nat.log2 i = (v - 1) * 2 ^ (Nat.log2 i - k) * 2 ^ k := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  rw [sub, sub, log2_div_pow, e, Nat.add_mul_div_right _ _ (by positivity)]

lemma under_sub {v a i : ℕ} (hv : 1 ≤ v) (ha : 1 ≤ a) (hi : 1 ≤ i) :
    Under (sub v a) (sub v i) ↔ Under a i := by
  have hk : Nat.log2 i - Nat.log2 a ≤ Nat.log2 i := Nat.sub_le _ _
  have hq : 1 ≤ i / 2 ^ (Nat.log2 i - Nat.log2 a) := by
    refine (Nat.one_le_div_iff (by positivity)).2 ?_
    exact (Nat.pow_le_pow_right (by omega) hk).trans (Nat.log2_self_le (by omega))
  unfold Under
  rw [log2_sub hv ha, log2_sub hv hi, Nat.add_sub_add_left, sub_div_pow hk]
  exact ⟨fun e => sub_inj v hq ha e, fun e => by rw [e]⟩

lemma under_trans {v b j : ℕ} (hb : Under v b) (hj : Under b j) (hl : Nat.log2 v ≤ Nat.log2 b) :
    Under v j := by
  unfold Under at *
  have h1 : Nat.log2 b ≤ Nat.log2 j := by
    have h2 := congrArg Nat.log2 hj
    rw [log2_div_pow] at h2
    omega
  rw [show Nat.log2 j - Nat.log2 v
      = (Nat.log2 j - Nat.log2 b) + (Nat.log2 b - Nat.log2 v) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, hj, hb]

/-! ### A branch visited as a tree of its own -/

lemma lastBitBack_sub_deep (t : ℕ → TCell G) {v m : ℕ} (hv : 1 ≤ v) (hpv : Present t v)
    (h1 : 2 ^ h ≤ m) (y : G) :
    lastBitBack h t (sub v m) (posOf t v + y) = lastBitBack h (subtree v t) m y := by
  have hm : 1 ≤ m := Nat.one_le_two_pow.trans h1
  have hk : h ≤ Nat.log2 m := (Nat.le_log2 (by omega)).2 h1
  have ha : 1 ≤ m / 2 ^ h := (Nat.one_le_div_iff (by positivity)).2 h1
  unfold lastBitBack
  rw [sub_div_pow hk, max_eq_right ha, max_eq_right (ha.trans (le_sub _ _)),
    ← List.getLast?_filter, ← List.getLast?_filter,
    filter_range_sub hv m hm _ (fun i => decide (Present (subtree v t) i ∧
      posOf (subtree v t) i = y ∧ Under (m / 2 ^ h) i)), List.getLast?_map, Option.map_map]
  · cases e : (List.filter _ (List.range m)).getLast? with
    | none => rfl
    | some i =>
      have hi := (List.mem_filter.1 (List.mem_of_getLast? e)).2
      have h1i : 1 ≤ i := (of_decide_eq_true hi).1.1
      simp only [Option.map_some, Function.comp, (subtree_kids t hv h1i).2]
  · simp [Present]
  · intro j hj
    have hu := (of_decide_eq_true hj).2.2
    have hb : Under v (sub v (m / 2 ^ h)) := (under_iff hv).2 ⟨_, ha, rfl⟩
    refine (under_iff hv).1 (under_trans hb hu ?_)
    rw [log2_sub hv ha]
    exact Nat.le_add_right _ _
  · intro i hi
    refine decide_eq_decide.2 ?_
    rw [present_sub t hv i hi, posOf_sub t hv i hi, add_right_inj, under_sub hv ha hi]
    exact ⟨fun hh => ⟨hh.1.2, hh.2.1, hh.2.2⟩, fun hh => ⟨⟨hpv, hh.1⟩, hh.2.1, hh.2.2⟩⟩

lemma visitsW_sub_deep {v : ℕ} (hv : 1 ≤ v) (φ : (ℕ → TCell G) → ℝ) (l : List ℕ)
    (hl : ∀ m ∈ l, 2 ^ h ≤ m) (h1 : 1 ≤ h) (t : ℕ → TCell G) (hpv : Present t v) :
    visitsW (lastBitBack h) P s r p (l.map (sub v)) (fun T => φ (subtree v T)) t
      = visitsW (lastBitBack h) P s r p l φ (subtree v t) := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    have hm := hl m (by simp)
    have h2 : 2 ≤ m := le_trans (by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h1) hm
    have hl' : ∀ m ∈ l, 2 ^ h ≤ m := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have hpres : Present t (sub v m) ↔ Present (subtree v t) m := by
      rw [present_sub t hv m (by omega), and_iff_right hpv]
    have hup : ∀ c : TCell G, Present (Function.update t (sub v m) c) v := by
      intro c
      refine (present_congr fun u hu => ?_).1 hpv
      have := sub_strictMono v (i := 1) (j := m) le_rfl (by omega)
      rw [sub_one hv] at this
      rw [Function.update_of_ne (by omega)]
    have hhalf : sub v m / 2 = sub v (m / 2) := by
      have e : sub v m = 2 * sub v (m / 2) + m % 2 := by
        rw [← sub_child (by omega) (by omega), Nat.div_add_mod]
      omega
    simp only [List.map_cons, visitsW, visitW, hpres]
    split_ifs
    · refine tsum_congr fun x => ?_
      rw [hhalf, posOf_sub t hv _ (by omega), add_assoc, lastBitBack_sub_deep t hv hpv hm]
      simp only [ih hl' _ (hup _), subtree_update t hv h2]
    · exact ih hl' t hpv

end StageB
end ArwLongrange
