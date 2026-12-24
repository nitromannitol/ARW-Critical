/-
The deferred jumps. First clause: each deferred jump uses up an address. The addresses of the
targets which the current tree has not delivered and the deferred jumps together are at most as many
as the arrivals.
-/
import LongRange.Forest.DomReadsPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- The addresses made by a visit are new arrivals, if no address is read twice. -/
lemma card_arrivals_visit (s : MStacks G) (y : G) (i : ℕ) (b : Bool) (w : List (Fin 2))
    {A : Finset (List (Fin 2))} {R : List (List (Fin 2) × G × ℕ)}
    (harr : ∀ u ∈ A, u = [] ∨ u ∈ R.map Prod.fst)
    (hnd : ((R ++ readsOf s y i (visitAt s y i b).1 w).map Prod.fst).Nodup) :
    (A ∪ (kidWords (visitAt s y i b).2.2 w).toFinset).card
      = A.card + (kidWords (visitAt s y i b).2.2 w).length := by
  obtain ⟨hj, h2⟩ := visitAt_jumps s y i b
  have hf := (readsOf_spec s y i (visitAt s y i b).1 w).1
  rw [hj] at hf
  have hK := kidWords_sublist (visitAt s y i b).2.2 w
  rw [List.map_append, hf] at hnd
  have hdis : Disjoint A (kidWords (visitAt s y i b).2.2 w).toFinset := by
    rw [Finset.disjoint_left]
    intro u hu huK
    have huk := hK.subset (List.mem_toFinset.1 huK)
    rcases harr u hu with h | h
    · exact (mem_kidList huk).1 h
    · exact (List.nodup_append.1 hnd).2.2 u h u huk rfl
  rw [Finset.card_union_of_disjoint hdis,
    List.toFinset_card_of_nodup ((kidList_nodup h2 w).sublist hK)]

/-- The deferred jumps of all trees and the targets not delivered, against the arrivals. -/
def DomCount (σ : PState G) (l : Lab G) : Prop :=
  (σ.done.map fun e => e.blocked.length).sum + (σ.cur.elim 0 fun e => e.blocked.length)
    + (curWords σ l).length ≤ l.arrivals.card

lemma count_tree {H : ℕ} {s : MStacks G} {σ : PState G} {l : Lab G} {e : Epoch G}
    (hc : σ.cur = some e) (h2 : 2 ≤ e.next) (hnil : l.todo e.next = [])
    (hlen : ∀ i, (l.todo i).length = (e.todo i).length)
    (harr : ∀ u ∈ l.arrivals, u = [] ∨ u ∈ l.reads.map Prod.fst)
    (hnd : ((labStep H s σ l).reads.map Prod.fst).Nodup)
    (h : DomCount σ l) : DomCount (step H s σ) (labStep H s σ l) := by
  have hstep : step H s σ = treeStep H s σ e := by simp only [step, hc]
  have h' : (σ.done.map fun e => e.blocked.length).sum + e.blocked.length
      + ((List.range e.next).flatMap l.todo).length ≤ l.arrivals.card := by
    simpa only [DomCount, curWords, hc, Option.elim_some] using h
  have hskip : DomCount {σ with cur := some {e with next := e.next + 1}} l := by
    simpa [DomCount, curWords, List.range_succ, hnil] using h'
  rw [hstep]
  unfold treeStep
  by_cases hb : numBound H (Fintype.card G) ≤ e.next
  · have hlab : labStep H s σ l = l := by simp only [labStep, hc, hb, true_or, ite_true]
    rw [ite_eq_left hb, hlab]
    simp only [DomCount, curWords, Option.elim_none, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil]
    omega
  rw [ite_eq_right hb]
  by_cases hp : Present e.tree e.next
  swap
  · have hlab : labStep H s σ l = l := by
      simp only [labStep, hc, hp, not_false_eq_true, or_true, ite_true]
    rw [ite_eq_left hp, hlab]
    exact hskip
  rw [ite_eq_right (not_not.2 hp)]
  have hpar : e.next / 2 < e.next := Nat.div_lt_self (by omega) one_lt_two
  cases hz : e.todo (e.next / 2) with
  | nil =>
    have hlab : labStep H s σ l = l := by
      simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false]
    rw [hlab]
    exact hskip
  | cons z rest =>
    obtain ⟨w, t, hwt⟩ : ∃ w t, l.todo (e.next / 2) = w :: t := by
      have := hlen (e.next / 2)
      rw [hz] at this
      cases hl : l.todo (e.next / 2) with
      | nil => rw [hl] at this; simp at this
      | cons w t => exact ⟨w, t, rfl⟩
    have hperm := (flatMap_range_head l.todo hpar hwt).length_eq
    rw [List.length_cons] at hperm
    dsimp only
    by_cases hbl : Blocked H e.seen e.tree e.next (z - e.root)
    · have hlab : labStep H s σ l = { l with
          todo := Function.update l.todo (e.next / 2) t, queue := l.queue ++ [w] } := by
        simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, ite_true,
          hwt, List.headD_cons, List.tail_cons]
      rw [ite_eq_left hbl, hlab]
      simp only [DomCount, curWords, Option.elim_some, List.length_append, List.length_singleton]
      omega
    · set v := visitAt s z (σ.log.count z) (σ.bit z) with hv
      set K := kidWords v.2.2 w with hK
      have hlab : labStep H s σ l = { l with
          vert := Function.update l.vert e.next w
          todo := Function.update (Function.update l.todo (e.next / 2) t) e.next K
          arrivals := l.arrivals ∪ K.toFinset
          reads := l.reads ++ readsOf s z (σ.log.count z) v.1 w } := by
        simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, hwt,
          List.headD_cons, List.tail_cons, ← hv, ← hK]
      rw [hlab] at hnd
      have hcard := card_arrivals_visit s z (σ.log.count z) (σ.bit z) w harr hnd
      rw [← hv, ← hK] at hcard
      rw [ite_eq_right hbl, hlab]
      change _ + e.blocked.length + ((List.range (e.next + 1)).flatMap
        (Function.update (Function.update l.todo (e.next / 2) t) e.next K)).length
          ≤ (l.arrivals ∪ K.toFinset).card
      rw [List.range_succ, List.flatMap_append, flatMap_range_update _ _ le_rfl, hcard]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Function.update_self,
        List.length_append]
      change (σ.done.map fun e => e.blocked.length).sum + _ + _ ≤ _
      omega

lemma count_free {H : ℕ} {s : MStacks G} {σ : PState G} {l : Lab G} (hc : σ.cur = none)
    (harr : ∀ u ∈ l.arrivals, u = [] ∨ u ∈ l.reads.map Prod.fst)
    (hnd : ((labStep H s σ l).reads.map Prod.fst).Nodup)
    (h : DomCount σ l) : DomCount (step H s σ) (labStep H s σ l) := by
  have h' : (σ.done.map fun e => e.blocked.length).sum ≤ l.arrivals.card := by
    simpa [DomCount, curWords, hc] using h
  cases hq : σ.queue with
  | cons y q =>
    have hstep : step H s σ = queueStep s σ y q := by simp only [step, hc, hq]
    have h1 : (queueStep s σ y q).cur = none := hc
    have h2 : (queueStep s σ y q).done = σ.done := rfl
    have h3 : l.arrivals ⊆ (labStep H s σ l).arrivals := by
      simp only [labStep, hc, hq]
      exact Finset.subset_union_left
    have := h'.trans (Finset.card_le_card h3)
    rw [hstep]
    simpa [DomCount, curWords, h1, h2] using this
  | nil =>
    cases hw : σ.waiting with
    | nil =>
      have h1 : step H s σ = σ := by simp only [step, hc, hq, hw]
      have h2 : labStep H s σ l = l := by simp only [labStep, hc, hq, hw]
      rw [h1, h2]
      exact h
    | cons x rest =>
      set w := l.waiting.headD [] with hww
      by_cases hx : x ∈ σ.used
      · have h1 : step H s σ = { σ with queue := [x], waiting := rest } := by
          simp only [step, hc, hq, hw, hx, ite_true]
        have h2 : labStep H s σ l = { l with queue := [w], waiting := l.waiting.tail } := by
          simp only [labStep, hc, hq, hw, hx, ite_true, ← hww]
        rw [h1, h2]
        exact h
      · set v := visitAt s x (σ.log.count x) (σ.bit x) with hv
        set K := kidWords v.2.2 w with hK
        have h1 : step H s σ = rootStep s σ x rest := by
          simp only [step, hc, hq, hw, hx, ite_false]
        have h2 : labStep H s σ l = { l with
            waiting := l.waiting.tail
            vert := Function.update (fun _ => []) 1 w
            todo := Function.update (fun _ => []) 1 K
            arrivals := l.arrivals ∪ K.toFinset
            reads := l.reads ++ readsOf s x (σ.log.count x) v.1 w } := by
          simp only [labStep, hc, hq, hw, hx, ite_false, ← hww, ← hv, ← hK]
        rw [h2] at hnd
        have hcard := card_arrivals_visit s x (σ.log.count x) (σ.bit x) w harr hnd
        rw [← hv, ← hK] at hcard
        rw [h1, h2]
        change (σ.done.map fun e => e.blocked.length).sum + 0
          + ((List.range 2).flatMap (Function.update (fun _ => []) 1 K)).length
            ≤ (l.arrivals ∪ K.toFinset).card
        have h3 : (List.range 2).flatMap (Function.update (fun _ => []) 1 K) = K := by
          simp [List.range_succ, Function.update_of_ne]
        rw [h3, hcard]
        omega

/-- **Each deferred jump uses up an address**: the first clause of `DomShapeBound`. -/
theorem domShape_count (dom : DomReadsBound) (todo : LinkTodoBound) (link : LinkGoodPiece)
    (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (n : ℕ) (hH : 1 ≤ H) :
    ((allTrees (labRun H s a n).1).map fun e => e.blocked.length).sum
      + (curWords (labRun H s a n).1 (labRun H s a n).2).length
        ≤ (labRun H s a n).2.arrivals.card := by
  have inv : ∀ n, DomCount (labRun H s a n).1 (labRun H s a n).2 := by
    intro n
    induction n with
    | zero => simp [labRun, DomCount, curWords, start, labStart]
    | succ n ih =>
      have hd := dom G H s a n hH
      have hd' := dom G H s a (n + 1) hH
      dsimp only at hd hd'
      obtain ⟨hσ, -, -, hlen, -, -, -, -, -, harr⟩ := hd
      have hnd := hd'.2.2.2.2.2.2.1
      rw [labRun_succ] at hnd ⊢
      cases hc : (labRun H s a n).1.cur with
      | none => exact count_free hc harr hnd ih
      | some e =>
        have hG := link G H s a (Pi.single 0 1) n
        have hT := todo G H s a (Pi.single 0 1) n hH
        unfold stateSeq at hσ
        rw [← hσ] at hG hT
        have he : e ∈ allTrees (labRun H s a n).1 := by simp [allTrees, hc]
        have hnil : (labRun H s a n).2.todo e.next = [] := by
          have := hlen e hc e.next
          rw [(hT.1 e hc).1 _ le_rfl] at this
          exact List.length_eq_zero_iff.1 this
        exact count_tree hc (hG.2.2.1 e he).1 hnil (hlen e hc) harr hnd ih
  have key : ∀ σ : PState G, ((allTrees σ).map fun e => e.blocked.length).sum
      = (σ.done.map fun e => e.blocked.length).sum
        + σ.cur.elim 0 fun e => e.blocked.length := by
    intro σ
    cases h : σ.cur <;> simp [allTrees, h]
  rw [key]
  exact inv n

end Forest
end ArwLongrange
