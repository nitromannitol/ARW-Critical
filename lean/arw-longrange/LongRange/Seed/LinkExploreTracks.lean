/-
`LinkExplorePiece`: the exploration with omitted steps follows a tree in which the retained
children are numbered first. The relation between the words of the exploration and the numbers of
the tree, and the bit which is read.
-/
import LongRange.Seed.LinkExploreLaw

open MeasureTheory ArwMonotonicity ArwLongrange.TreeMark ArwLongrange.TreeVisits
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Link

variable {d h : ℕ}

/-! ## The state which belongs to a tree -/

/-- The word `e j` stands for the vertex `j` of the tree, for the vertices below `2 * m`; the words
are ordered by prefix as the vertices are. -/
structure Tracks (t : ℕ → TCell (Site d)) (e : ℕ → List (Fin 2)) (m : ℕ) : Prop where
  len : ∀ j, Present t j → j < 2 * m → (e j).length = (addr j).length
  pre : ∀ i j, Present t i → Present t j → i < 2 * m → j < 2 * m →
    (e i <+: e j ↔ addr i <+: addr j)

/-- The processed vertices before `m`, the last first. -/
def doneT (t : ℕ → TCell (Site d)) (e : ℕ → List (Fin 2)) (m : ℕ) : List (Visit d) :=
  ((List.range' 1 (m - 1)).filter fun j => decide (Present t j)).reverse.map
    fun j => ⟨e j, posOf t j, (t j).bit⟩

/-- The waiting vertices from `a` on, `n` numbers, with the positions of their parents. -/
def pendT (t : ℕ → TCell (Site d)) (e : ℕ → List (Fin 2)) (a n : ℕ) :
    List (List (Fin 2) × Site d) :=
  ((List.range' a n).filter fun j => decide (Present t j)).map fun j => (e j, posOf t (j / 2))

/-- The words of the children of `m`, those of the retained children `k` first. -/
def newE (e : ℕ → List (Fin 2)) (m : ℕ) (k : List ℕ) : ℕ → List (Fin 2) := fun j =>
  if 2 * m ≤ j then e m ++ [Fin.ofNat 2 (k.getD (j - 2 * m) 0)] else e j

lemma le_of_addr_prefix {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) (H : addr a <+: addr j) : a ≤ j := by
  have H' := (prefix_iff_under ha hj).1 H
  unfold Under at H'
  rw [← H']
  exact Nat.div_le_self _ _

/-- No vertex below `2 * m` is a proper descendant of `m`. -/
lemma not_below {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j < 2 * m) (H : addr m <+: addr j) :
    (addr j).length ≤ (addr m).length := by
  by_contra hlt
  obtain ⟨u, hu⟩ := H
  cases u with
  | nil =>
    rw [← hu] at hlt
    simp at hlt
  | cons x u =>
    have : addr (2 * m + x.val) <+: addr j := by
      rw [addr_child hm x.isLt, ← hu]
      have e : Fin.ofNat 2 x.val = x :=
        Fin.ext (by simp [])
      rw [e]
      exact ⟨u, by simp⟩
    have := le_of_addr_prefix (by omega) hj this
    omega

lemma sublist_two {k : List ℕ} (hk : k.Sublist (List.range 2)) :
    k = [] ∨ k = [0] ∨ k = [1] ∨ k = [0, 1] := by
  have e : (List.range 2).sublists = [[], [0], [1], [0, 1]] := by decide
  have := List.mem_sublists.2 hk
  rw [e] at this
  simpa using this

/-- The ancestor of a vertex which is there is there. -/
lemma present_ancestor {t : ℕ → TCell (Site d)} {m : ℕ} (hm : Present t m) (h : ℕ) :
    Present t (max 1 (m / 2 ^ h)) := by
  rcases Nat.eq_zero_or_pos (m / 2 ^ h) with h0 | h0
  · rw [h0]
    exact TreeVisits.present_one t
  · rw [max_eq_right (by omega : 1 ≤ m / 2 ^ h)]
    refine ⟨h0, fun k hk => ?_⟩
    rw [log2_div] at hk
    have := hm.2 (h + k) (by omega)
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
      ← add_assoc]

/-! ## The bit which is read -/

lemma memBit_doneT {t : ℕ → TCell (Site d)} {e : ℕ → List (Fin 2)} {m : ℕ}
    (hT : Tracks t e m) (hm : Present t m) (x : Site d) (a : Bool) :
    memBit h (doneT t e m) (e m) x a = (lastBitBack h t m x).getD a := by
  have hm1 : 1 ≤ m := hm.1
  set b := max 1 (m / 2 ^ h) with hb
  have hb1 : 1 ≤ b := le_max_left _ _
  have hbm : b ≤ m := max_le hm1 (Nat.div_le_self _ _)
  have hbp : Present t b := present_ancestor hm h
  have htake : (e m).take ((e m).length - h) = e b := by
    have h1 : addr b <+: addr m := by
      rw [hb, ← take_addr hm1 h]
      exact List.take_prefix _ _
    have h2 : e b <+: e m := (hT.pre b m hbp hm (by omega) (by omega)).2 h1
    have h3 : (e b).length = (e m).length - h := by
      rw [hT.len b hbp (by omega), hT.len m hm (by omega), hb, ← take_addr hm1 h,
        List.length_take]
      omega
    rw [List.prefix_iff_eq_take.1 h2, h3]
  set Q : ℕ → Bool := fun j =>
    decide (Present t j ∧ posOf t j = x ∧ Under (max 1 (m / 2 ^ h)) j) with hQ
  have hrange : (List.range m).reverse = (List.range' 1 (m - 1)).reverse ++ [0] := by
    have : List.range m = 0 :: List.range' 1 (m - 1) := by
      rw [List.range_eq_range']
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rfl
    rw [this, List.reverse_cons]
  have h0 : Q 0 = false := by
    have : ¬ Present t 0 := fun H => by
      have := H.1
      omega
    simp [hQ, this]
  have hfind : (List.range m).reverse.find? Q = (List.range' 1 (m - 1)).reverse.find? Q := by
    rw [hrange, List.find?_append]
    simp [h0]
  have hdone : (doneT t e m).find?
        (fun v => decide (v.pos = x ∧ (e m).take ((e m).length - h) <+: v.addr))
      = ((List.range' 1 (m - 1)).reverse.find? Q).map
        fun j => (⟨e j, posOf t j, (t j).bit⟩ : Visit d) := by
    rw [doneT, List.find?_map, ← List.filter_reverse, List.find?_filter]
    congr 1
    have key : ∀ l : List ℕ, (∀ j ∈ l, j < m) →
        l.find? (fun j => decide (decide (Present t j) = true ∧
          ((fun v : Visit d => decide (v.pos = x ∧ (e m).take ((e m).length - h) <+: v.addr)) ∘
            fun j => (⟨e j, posOf t j, (t j).bit⟩ : Visit d)) j = true)) = l.find? Q := by
      intro l hl
      induction l with
      | nil => rfl
      | cons j l ih =>
        have hj : j < m := hl j List.mem_cons_self
        have eq : decide (decide (Present t j) = true ∧
            ((fun v : Visit d => decide (v.pos = x ∧ (e m).take ((e m).length - h) <+: v.addr)) ∘
              fun j => (⟨e j, posOf t j, (t j).bit⟩ : Visit d)) j = true) = Q j := by
          rw [hQ]
          refine decide_eq_decide.2 ?_
          simp only [Function.comp, decide_eq_true_eq, htake]
          refine and_congr_right fun hp => and_congr_right fun _ => ?_
          rw [hT.pre b j hbp hp (by omega) (by omega), prefix_iff_under hb1 hp.1]
        rw [List.find?_cons, List.find?_cons, eq,
          ih fun i hi => hl i (List.mem_cons_of_mem _ hi)]
    refine key _ fun j hj => ?_
    rw [List.mem_reverse, List.mem_range'_1] at hj
    omega
  unfold memBit lastBitBack
  rw [hdone, ← hQ, hfind]
  cases (List.range' 1 (m - 1)).reverse.find? Q <;> rfl

end Link
end StageB
end ArwLongrange
