/-
Addresses are used once. An arrival is taken from the arrivals not yet handled exactly once; the
jumps of that visit get its address with one letter more, and places of the stacks which were not
read before.
-/
import LongRange.StageBFarCut

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## One visit -/

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- Before the next jump there are only sleeps. -/
lemma none_before_nextJump (s : MStacks G) (y : G) (i k : ℕ) (hk : k < nextJump s y i) :
    s y (i + k) = none := by
  unfold nextJump at hk
  split_ifs at hk with h
  · exact not_not.1 (Nat.find_min h hk)
  · exact absurd hk (Nat.not_lt_zero _)

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma oneLeft_jumps (s : MStacks G) (y : G) (i : ℕ) :
    (List.range (oneLeft s y i).1).filterMap (fun k => s y (i + k)) = (oneLeft s y i).2.2 ∧
      (oneLeft s y i).2.2.length ≤ 1 := by
  unfold oneLeft
  cases h : s y i <;> simp [h]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- The jumps among the instructions of a visit are its targets, and there are at most two. -/
lemma visitAt_jumps (s : MStacks G) (y : G) (i : ℕ) (b : Bool) :
    (List.range (visitAt s y i b).1).filterMap (fun k => s y (i + k)) = (visitAt s y i b).2.2 ∧
      (visitAt s y i b).2.2.length ≤ 2 := by
  cases b
  · have h := oneLeft_jumps s y i
    simp only [visitAt, Bool.false_eq_true, ite_false]
    exact ⟨h.1, h.2.trans one_le_two⟩
  simp only [visitAt, ite_true]
  cases h : s y (i + nextJump s y i) with
  | none => simp
  | some t =>
    have hv := oneLeft_jumps s y (i + nextJump s y i + 1)
    have h0 : (List.range (nextJump s y i)).filterMap (fun k => s y (i + k)) = [] :=
      List.filterMap_eq_nil_iff.2 fun k hk =>
        none_before_nextJump s y i k (List.mem_range.1 hk)
    refine ⟨?_, Nat.succ_le_succ hv.2⟩
    dsimp only
    rw [List.range_add, List.range_succ, List.filterMap_append, List.filterMap_append, h0,
      List.filterMap_map, List.nil_append]
    have h1 : ((fun k => s y (i + k)) ∘ fun x => nextJump s y i + 1 + x)
        = fun k => s y (i + nextJump s y i + 1 + k) :=
      funext fun k => by
        change s y (i + (nextJump s y i + 1 + k)) = _
        exact congrArg (s y) (by omega)
    rw [h1, hv.1]
    simp [h]

/-! ## The addresses of one visit -/

/-- The addresses of the first `n` jumps of a visit by the arrival `w`. -/
def kidList (n : ℕ) (w : List (Fin 2)) : List (List (Fin 2)) :=
  (List.range n).map fun j => w ++ [Fin.ofNat 2 j]

lemma kidList_nodup {n : ℕ} (hn : n ≤ 2) (w : List (Fin 2)) : (kidList n w).Nodup := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [kidList, List.range_succ]

lemma mem_kidList {n : ℕ} {w q : List (Fin 2)} (h : q ∈ kidList n w) :
    q ≠ [] ∧ q.dropLast = w := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
  simp

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma kidWords_sublist (l : List (Option G)) (w : List (Fin 2)) :
    (kidWords l w).Sublist (kidList l.length w) := by
  have key : ∀ (g : Option G × ℕ → List (Fin 2)) (t : List (Option G × ℕ)),
      (t.filterMap fun q => q.1.map fun _ => g q) = (t.filter fun q => q.1.isSome).map g := by
    intro g t
    induction t with
    | nil => rfl
    | cons q t ih => rcases q with ⟨_ | a, j⟩ <;> simp [ih]
  have h : kidWords l w = (l.zipIdx.filter fun q => q.1.isSome).map
      fun q => w ++ [Fin.ofNat 2 q.2] := key _ _
  have h' : kidList l.length w = l.zipIdx.map fun q => w ++ [Fin.ofNat 2 q.2] := by
    have := congrArg (List.map fun j => w ++ [Fin.ofNat 2 j]) (List.zipIdx_map_snd 0 l)
    rw [List.map_map, ← List.range_eq_range'] at this
    exact this.symm
  rw [h, h']
  exact List.filter_sublist.map _

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma kidWords_length (l : List (Option G)) (w : List (Fin 2)) :
    (kidWords l w).length = (l.filterMap id).length := by
  have h : ∀ (g : Option G × ℕ → List (Fin 2)) (n : ℕ),
      ((l.zipIdx n).filterMap fun q => q.1.map fun _ => g q).length = (l.filterMap id).length := by
    intro g
    induction l with
    | nil => simp
    | cons a t ih =>
      intro n
      cases a <;> simp [List.zipIdx_cons, ih]
  exact h _ 0

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- The reads of a visit: their addresses are the first addresses below `w`, one for each jump, and
their places are distinct jumps among the instructions used. -/
lemma readsOf_spec (s : MStacks G) (y : G) (i m : ℕ) (w : List (Fin 2)) :
    (readsOf s y i m w).map Prod.fst
        = kidList ((List.range m).filterMap fun k => s y (i + k)).length w ∧
      ((readsOf s y i m w).map Prod.snd).Nodup ∧
      ∀ q ∈ readsOf s y i m w, ∃ k < m, q.2 = (y, i + k) ∧ (s y (i + k)).isSome := by
  set F := (List.range m).filter fun k => (s y (i + k)).isSome with hF
  have hlen : ((List.range m).filterMap fun k => s y (i + k)).length = F.length := by
    rw [hF]
    induction List.range m with
    | nil => rfl
    | cons k t ih => cases h : s y (i + k) <;> simp [h, ih]
  have hdef : readsOf s y i m w
      = F.zipIdx.map fun q => (w ++ [Fin.ofNat 2 q.2], y, i + q.1) := rfl
  have h1 : (readsOf s y i m w).map Prod.fst = kidList F.length w := by
    have := congrArg (List.map fun j => w ++ [Fin.ofNat 2 j]) (List.zipIdx_map_snd 0 F)
    rw [List.map_map, ← List.range_eq_range'] at this
    rw [hdef, List.map_map]
    exact this
  have h2 : (readsOf s y i m w).map Prod.snd = F.map fun k => (y, i + k) := by
    have := congrArg (List.map fun k => (y, i + k)) (List.zipIdx_map_fst 0 F)
    rw [List.map_map] at this
    rw [hdef, List.map_map]
    exact this
  refine ⟨by rw [h1, hlen], ?_, fun q hq => ?_⟩
  · rw [h2]
    refine (List.nodup_range.filter _).map fun a b h => ?_
    exact Nat.add_left_cancel (Prod.ext_iff.1 h).2
  · have : q.2 ∈ F.map fun k => (y, i + k) := h2 ▸ List.mem_map_of_mem hq
    obtain ⟨k, hk, he⟩ := List.mem_map.1 this
    rw [hF, List.mem_filter, List.mem_range] at hk
    exact ⟨k, hk.1, he.symm, hk.2⟩

/-! ## Lists -/

lemma flatMap_range_update {α : Type} (f : ℕ → List α) (x : List α) {n m : ℕ} (h : n ≤ m) :
    (List.range n).flatMap (Function.update f m x) = (List.range n).flatMap f := by
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun k hk => ?_)
  exact Function.update_of_ne (by rw [List.mem_range] at hk; omega) _ _

/-- Taking the head off one of the lists takes it out of all of them together. -/
lemma flatMap_range_head {α : Type} (f : ℕ → List α) {a : α} {t : List α} {n k : ℕ} (hk : k < n)
    (hf : f k = a :: t) :
    ((List.range n).flatMap f).Perm (a :: (List.range n).flatMap (Function.update f k t)) := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h
    · rw [flatMap_range_update f t le_rfl, hf, Function.update_self]
      exact List.perm_middle
    · rw [Function.update_of_ne (by omega : n ≠ k)]
      exact (ih h).append_right _

/-- Splitting one of two lists of the same length by a test on the entries of the other. -/
lemma zip_split {α β : Type} (p : α → Bool) {a : List α} {b : List β} (h : a.length = b.length) :
    (((a.zip b).filter fun q => p q.1).map Prod.snd).length = (a.filter p).length ∧
    (((a.zip b).filter fun q => !p q.1).map Prod.snd).length = (a.filter fun x => !p x).length ∧
    (((a.zip b).filter fun q => p q.1).map Prod.snd
      ++ ((a.zip b).filter fun q => !p q.1).map Prod.snd).Perm b := by
  have key : ∀ r : α → Bool, (((a.zip b).filter fun q => r q.1).map Prod.snd).length
      = (a.filter r).length := by
    intro r
    have : ((a.zip b).filter fun q => r q.1).map Prod.fst = a.filter r := by
      conv_rhs => rw [← List.map_fst_zip (l₁ := a) (l₂ := b) h.le]
      rw [List.filter_map]
      rfl
    rw [← this, List.length_map, List.length_map]
  refine ⟨key p, key (fun x => !p x), ?_⟩
  rw [← List.map_append]
  refine ((List.filter_append_perm (fun q : α × β => p q.1) (a.zip b)).map Prod.snd).trans ?_
  rw [List.map_snd_zip h.ge]

/-! ## The invariant -/

/-- The arrivals `A`, those of them not yet handled `W`, and the reads `R`. -/
structure Addr (s : MStacks G) (log : List G) (A : Finset (List (Fin 2)))
    (W : List (List (Fin 2))) (R : List (List (Fin 2) × G × ℕ)) : Prop where
  nodup : W.Nodup
  sub : ∀ w ∈ W, w ∈ A
  fst : (R.map Prod.fst).Nodup
  snd : (R.map Prod.snd).Nodup
  read : ∀ q ∈ R, (s q.2.1 q.2.2).isSome ∧ q.2.2 < log.count q.2.1 ∧ q.1 ≠ [] ∧
    q.1.dropLast ∈ A ∧ q.1.dropLast ∉ W
  arr : ∀ w ∈ A, w = [] ∨ w ∈ R.map Prod.fst

omit [AddCommGroup G] [Fintype G] in
/-- Arrivals may move, and may be dropped. -/
lemma Addr.subperm {s : MStacks G} {log A W W' R} (h : Addr s log A W R) (hW : W'.Subperm W) :
    Addr s log A W' R := by
  obtain ⟨l, hp, hs⟩ := hW
  have hsub : ∀ w ∈ W', w ∈ W := fun w hw => hs.subset (hp.mem_iff.2 hw)
  exact ⟨hp.nodup_iff.1 (h.nodup.sublist hs), fun w hw => h.sub w (hsub w hw), h.fst, h.snd,
    fun q hq => ⟨(h.read q hq).1, (h.read q hq).2.1, (h.read q hq).2.2.1, (h.read q hq).2.2.2.1,
      fun hc => (h.read q hq).2.2.2.2 (hsub _ hc)⟩, h.arr⟩

omit [AddCommGroup G] [Fintype G] in
/-- The arrival `w` is handled: a visit to `y`. -/
lemma Addr.visit {s : MStacks G} {log : List G} {A w W R} (h : Addr s log A (w :: W) R)
    (y : G) (b : Bool) :
    let v := visitAt s y (log.count y) b
    Addr s (log ++ List.replicate v.1 y) (A ∪ (kidWords v.2.2 w).toFinset)
      (W ++ kidWords v.2.2 w) (R ++ readsOf s y (log.count y) v.1 w) := by
  intro v
  obtain ⟨hj, h2⟩ := visitAt_jumps s y (log.count y) b
  change _ = v.2.2 at hj
  change v.2.2.length ≤ 2 at h2
  obtain ⟨hf, hs, hq⟩ := readsOf_spec s y (log.count y) v.1 w
  rw [hj] at hf
  set K := kidWords v.2.2 w with hK
  set Rn := readsOf s y (log.count y) v.1 w with hRn
  have hKs : K.Sublist (kidList v.2.2.length w) := kidWords_sublist _ _
  have hwA : w ∈ A := h.sub w List.mem_cons_self
  have hwW : w ∉ W := (List.nodup_cons.1 h.nodup).1
  have hfresh : ∀ q ∈ R, q.1.dropLast ≠ w := fun q hqR e =>
    (h.read q hqR).2.2.2.2 (e ▸ List.mem_cons_self)
  have hKA : ∀ x ∈ K, x ∉ A := by
    intro x hx hxA
    obtain ⟨hne, hd⟩ := mem_kidList (hKs.subset hx)
    rcases h.arr x hxA with h0 | h0
    · exact hne h0
    · obtain ⟨q, hqR, rfl⟩ := List.mem_map.1 h0
      exact hfresh q hqR hd
  have hcount : ∀ z, log.count z ≤ (log ++ List.replicate v.1 y).count z := fun z => by
    rw [List.count_append]
    exact Nat.le_add_right _ _
  refine ⟨?_, fun x hx => ?_, ?_, ?_, fun q hqR => ?_, fun x hx => ?_⟩
  · exact (List.nodup_cons.1 h.nodup).2.append ((kidList_nodup h2 w).sublist hKs)
      (fun x hxW hxK => hKA x hxK (h.sub x (List.mem_cons_of_mem _ hxW)))
  · rcases List.mem_append.1 hx with hx | hx
    · exact Finset.mem_union_left _ (h.sub x (List.mem_cons_of_mem _ hx))
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 hx)
  · rw [List.map_append]
    refine h.fst.append (hf ▸ kidList_nodup h2 w) fun x hx hxn => ?_
    rw [hf] at hxn
    obtain ⟨q, hqR, rfl⟩ := List.mem_map.1 hx
    exact hfresh q hqR (mem_kidList hxn).2
  · rw [List.map_append]
    refine h.snd.append hs fun x hx hxn => ?_
    obtain ⟨q, hqR, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q', hq', he⟩ := List.mem_map.1 hxn
    obtain ⟨k, -, hk, -⟩ := hq q' hq'
    have h1 := (h.read q hqR).2.1
    rw [← he, hk] at h1
    exact absurd h1 (Nat.not_lt.2 (Nat.le_add_right _ _))
  · rcases List.mem_append.1 hqR with hqR | hqR
    · obtain ⟨a1, a2, a3, a4, a5⟩ := h.read q hqR
      refine ⟨a1, a2.trans_le (hcount _), a3, Finset.mem_union_left _ a4, fun hc => ?_⟩
      rcases List.mem_append.1 hc with hc | hc
      · exact a5 (List.mem_cons_of_mem _ hc)
      · exact hKA _ hc a4
    · obtain ⟨k, hk, he, hsome⟩ := hq q hqR
      have hq1 : q.1 ∈ kidList v.2.2.length w := hf ▸ List.mem_map_of_mem hqR
      obtain ⟨hne, hd⟩ := mem_kidList hq1
      rw [he, hd]
      refine ⟨hsome, ?_, hne, Finset.mem_union_left _ hwA, fun hc => ?_⟩
      · change log.count y + k < (log ++ List.replicate v.1 y).count y
        rw [List.count_append, List.count_replicate_self]
        omega
      · rcases List.mem_append.1 hc with hc | hc
        · exact hwW hc
        · exact hKA _ hc hwA
  · rw [List.map_append, List.mem_append]
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (h.arr x hx).imp_right Or.inl
    · right; right
      rw [hf]
      exact hKs.subset (List.mem_toFinset.1 hx)

/-! ## One step -/

/-- The lists of addresses run beside those of the process. -/
structure Lens (σ : PState G) (l : Lab G) : Prop where
  queue : l.queue.length = σ.queue.length
  waiting : l.waiting.length = σ.waiting.length
  todo : ∀ e, σ.cur = some e → ∀ i, (l.todo i).length = (e.todo i).length

/-- The invariant of the state and its addresses. -/
def DomInv (s : MStacks G) (q : PState G × Lab G) : Prop :=
  Lens q.1 q.2 ∧ Addr s q.1.log q.2.arrivals (words q.1 q.2) q.2.reads

lemma dom_tree {H : ℕ} {s : MStacks G} {σ : PState G} {l : Lab G} {e : Epoch G}
    (hc : σ.cur = some e) (h2 : 2 ≤ e.next) (hT : ∀ i, e.next ≤ i → e.todo i = [])
    (h : DomInv s (σ, l)) : DomInv s (step H s σ, labStep H s σ l) := by
  obtain ⟨hL, hA⟩ := h
  dsimp only at hL hA
  have htodo := hL.todo e hc
  have hwords : words σ l = l.queue ++ l.waiting ++ (List.range e.next).flatMap l.todo := by
    simp [words, curWords, hc]
  have hstep : step H s σ = treeStep H s σ e := by simp only [step, hc]
  have hnil : l.todo e.next = [] := by
    have := htodo e.next
    rw [hT _ le_rfl] at this
    exact List.length_eq_zero_iff.1 this
  have hskip : l.todo (e.next) = [] → DomInv s ({σ with cur := some {e with next := e.next + 1}}, l) := by
    intro h0
    refine ⟨⟨hL.queue, hL.waiting, fun e' he' => ?_⟩, ?_⟩
    · obtain rfl := (Option.some.inj he').symm
      exact htodo
    · dsimp only
      have : words {σ with cur := some {e with next := e.next + 1}} l = words σ l := by
        rw [hwords]
        simp [words, curWords, List.range_succ, h0]
      rw [this]
      exact hA
  rw [hstep]
  unfold treeStep
  by_cases hb : numBound H (Fintype.card G) ≤ e.next
  · have hlab : labStep H s σ l = l := by simp only [labStep, hc, hb, true_or, ite_true]
    rw [ite_eq_left hb, hlab]
    refine ⟨⟨hL.queue, hL.waiting, fun e' he' => ?_⟩, hA.subperm ?_⟩
    · exact absurd he' (by simp)
    · have : words {σ with cur := none, done := σ.done ++ [e]} l = l.queue ++ l.waiting := by
        simp [words, curWords]
      rw [this, hwords]
      exact (List.sublist_append_left _ _).subperm
  rw [ite_eq_right hb]
  by_cases hp : Present e.tree e.next
  swap
  · have hlab : labStep H s σ l = l := by
      simp only [labStep, hc, hp, not_false_eq_true, or_true, ite_true]
    rw [ite_eq_left hp, hlab]
    exact hskip hnil
  rw [ite_eq_right (not_not.2 hp)]
  have hpar : e.next / 2 < e.next := Nat.div_lt_self (by omega) one_lt_two
  cases hz : e.todo (e.next / 2) with
  | nil =>
    have hlab : labStep H s σ l = l := by
      simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false]
    rw [hlab]
    exact hskip hnil
  | cons z rest =>
    have hlen := htodo (e.next / 2)
    rw [hz] at hlen
    obtain ⟨w, t, hwt⟩ : ∃ w t, l.todo (e.next / 2) = w :: t := by
      cases hl : l.todo (e.next / 2) with
      | nil => rw [hl] at hlen; simp at hlen
      | cons w t => exact ⟨w, t, rfl⟩
    have ht : t.length = rest.length := by
      rw [hwt] at hlen
      exact Nat.succ.inj hlen
    have hperm := flatMap_range_head l.todo hpar hwt
    have hup : ∀ i, (Function.update l.todo (e.next / 2) t i).length
        = (Function.update e.todo (e.next / 2) rest i).length := by
      intro i
      rcases eq_or_ne i (e.next / 2) with rfl | hi
      · simpa using ht
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact htodo i
    dsimp only
    by_cases hbl : Blocked H e.seen e.tree e.next (z - e.root)
    · have hlab : labStep H s σ l = { l with
          todo := Function.update l.todo (e.next / 2) t, queue := l.queue ++ [w] } := by
        simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, ite_true,
          hwt, List.headD_cons, List.tail_cons]
      rw [ite_eq_left hbl, hlab]
      refine ⟨⟨by simpa using hL.queue, hL.waiting, fun e' he' => ?_⟩, hA.subperm ?_⟩
      · obtain rfl := (Option.some.inj he').symm
        exact hup
      · refine List.Perm.subperm ?_
        rw [hwords]
        simp only [words, curWords, Option.elim_some, List.append_assoc, List.singleton_append]
        refine List.Perm.append_left _ ?_
        exact (List.perm_middle.symm).trans (List.Perm.append_left _ hperm.symm)
    · set v := visitAt s z (σ.log.count z) (σ.bit z) with hv
      set K := kidWords v.2.2 w with hK
      have hlab : labStep H s σ l = { l with
          vert := Function.update l.vert e.next w
          todo := Function.update (Function.update l.todo (e.next / 2) t) e.next K
          arrivals := l.arrivals ∪ K.toFinset
          reads := l.reads ++ readsOf s z (σ.log.count z) v.1 w } := by
        simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, hwt,
          List.headD_cons, List.tail_cons, ← hv, ← hK]
      rw [ite_eq_right hbl, hlab]
      refine ⟨⟨hL.queue, hL.waiting, fun e' he' => ?_⟩, ?_⟩
      · obtain rfl := (Option.some.inj he').symm
        intro i
        change (Function.update (Function.update l.todo (e.next / 2) t) e.next K i).length
          = (Function.update (Function.update e.todo (e.next / 2) rest) e.next
              (v.2.2.filterMap id) i).length
        rcases eq_or_ne i e.next with rfl | hi
        · rw [Function.update_self, Function.update_self]
          exact kidWords_length _ _
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          exact hup i
      · set W := l.queue ++ l.waiting
          ++ (List.range e.next).flatMap (Function.update l.todo (e.next / 2) t) with hW
        have hA1 : Addr s σ.log l.arrivals (w :: W) l.reads := by
          refine hA.subperm (List.Perm.subperm ?_)
          rw [hwords, hW]
          exact (List.perm_middle.symm).trans (List.Perm.append_left _ hperm.symm)
        have hA2 := hA1.visit z (σ.bit z)
        have hw' : (l.queue ++ l.waiting ++ (List.range (e.next + 1)).flatMap
            (Function.update (Function.update l.todo (e.next / 2) t) e.next K)) = W ++ K := by
          rw [List.range_succ, List.flatMap_append, flatMap_range_update _ _ le_rfl, hW]
          simp [List.append_assoc]
        change Addr s (σ.log ++ List.replicate v.1 z) (l.arrivals ∪ K.toFinset)
          (l.queue ++ l.waiting ++ (List.range (e.next + 1)).flatMap
            (Function.update (Function.update l.todo (e.next / 2) t) e.next K))
          (l.reads ++ readsOf s z (σ.log.count z) v.1 w)
        rw [hw']
        exact hA2

lemma dom_free {H : ℕ} {s : MStacks G} {σ : PState G} {l : Lab G} (hc : σ.cur = none)
    (h : DomInv s (σ, l)) : DomInv s (step H s σ, labStep H s σ l) := by
  obtain ⟨hL, hA⟩ := h
  dsimp only at hL hA
  have hwords : words σ l = l.queue ++ l.waiting := by simp [words, curWords, hc]
  cases hq : σ.queue with
  | cons y q =>
    obtain ⟨w, lq, hwq⟩ : ∃ w lq, l.queue = w :: lq := by
      have := hL.queue
      rw [hq] at this
      cases hl : l.queue with
      | nil => rw [hl] at this; simp at this
      | cons w lq => exact ⟨w, lq, rfl⟩
    have hlq : lq.length = q.length := by
      have := hL.queue
      rw [hq, hwq] at this
      exact Nat.succ.inj this
    set v := visitAt s y (σ.log.count y) (σ.bit y) with hv
    set K := kidWords v.2.2 w with hK
    set T := v.2.2.filterMap id with hT
    have hTK : T.length = K.length := (kidWords_length _ _).symm
    obtain ⟨z1, z2, z3⟩ := zip_split (fun x => decide (x ∈ insert y σ.used)) hTK
    have hstep : step H s σ = queueStep s σ y q := by simp only [step, hc, hq]
    have hlab : labStep H s σ l = { l with
        queue := lq ++ ((T.zip K).filter fun p => decide (p.1 ∈ insert y σ.used)).map Prod.snd
        waiting := l.waiting
          ++ ((T.zip K).filter fun p => !decide (p.1 ∈ insert y σ.used)).map Prod.snd
        arrivals := l.arrivals ∪ K.toFinset
        reads := l.reads ++ readsOf s y (σ.log.count y) v.1 w } := by
      simp only [labStep, hc, hq, hwq, List.headD_cons, List.tail_cons, visitSite, ← hv, ← hK,
        ← hT, decide_not]
    rw [hstep, hlab]
    refine ⟨⟨?_, ?_, fun e' he' => ?_⟩, ?_⟩
    · change _ = (q ++ T.filter fun x => decide (x ∈ insert y σ.used)).length
      rw [List.length_append, List.length_append, z1, hlq]
    · change _ = (σ.waiting ++ T.filter fun x => decide (x ∉ insert y σ.used)).length
      simp only [decide_not]
      rw [List.length_append, List.length_append, z2, hL.waiting]
    · change σ.cur = some e' at he'
      rw [hc] at he'
      exact absurd he' (by simp)
    · have hA1 : Addr s σ.log l.arrivals (w :: (lq ++ l.waiting)) l.reads := by
        rwa [hwords, hwq] at hA
      refine (hA1.visit y (σ.bit y)).subperm (List.Perm.subperm ?_)
      have : ∀ Q W : List (List (Fin 2)), words (queueStep s σ y q)
          { l with queue := Q, waiting := W, arrivals := l.arrivals ∪ K.toFinset,
                   reads := l.reads ++ readsOf s y (σ.log.count y) v.1 w } = Q ++ W := by
        intro Q W
        have : (queueStep s σ y q).cur = none := hc
        simp [words, curWords, this]
      rw [this]
      change List.Perm _ (lq ++ l.waiting ++ K)
      rw [List.append_assoc, List.append_assoc]
      refine List.Perm.append_left _ ?_
      refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ z3)
  | nil =>
    have hlq : l.queue = [] := by
      have := hL.queue
      rw [hq] at this
      exact List.length_eq_zero_iff.1 this
    cases hw : σ.waiting with
    | nil =>
      have h1 : step H s σ = σ := by simp only [step, hc, hq, hw]
      have h2 : labStep H s σ l = l := by simp only [labStep, hc, hq, hw]
      rw [h1, h2]
      exact ⟨hL, hA⟩
    | cons x rest =>
      obtain ⟨w, lw, hww⟩ : ∃ w lw, l.waiting = w :: lw := by
        have := hL.waiting
        rw [hw] at this
        cases hl : l.waiting with
        | nil => rw [hl] at this; simp at this
        | cons w lw => exact ⟨w, lw, rfl⟩
      have hlw : lw.length = rest.length := by
        have := hL.waiting
        rw [hw, hww] at this
        exact Nat.succ.inj this
      by_cases hx : x ∈ σ.used
      · have h1 : step H s σ = { σ with queue := [x], waiting := rest } := by
          simp only [step, hc, hq, hw, hx, ite_true]
        have h2 : labStep H s σ l = { l with queue := [w], waiting := lw } := by
          simp only [labStep, hc, hq, hw, hx, ite_true, hww, List.headD_cons, List.tail_cons]
        rw [h1, h2]
        refine ⟨⟨rfl, hlw, fun e' he' => ?_⟩, ?_⟩
        · change σ.cur = some e' at he'
          rw [hc] at he'
          exact absurd he' (by simp)
        · have : words { σ with queue := [x], waiting := rest } { l with queue := [w], waiting := lw }
              = words σ l := by
            rw [hwords, hlq, hww]
            simp [words, curWords, hc]
          dsimp only
          rw [this]
          exact hA
      · set v := visitAt s x (σ.log.count x) (σ.bit x) with hv
        set K := kidWords v.2.2 w with hK
        have h1 : step H s σ = rootStep s σ x rest := by
          simp only [step, hc, hq, hw, hx, ite_false]
        have h2 : labStep H s σ l = { l with
            waiting := lw
            vert := Function.update (fun _ => []) 1 w
            todo := Function.update (fun _ => []) 1 K
            arrivals := l.arrivals ∪ K.toFinset
            reads := l.reads ++ readsOf s x (σ.log.count x) v.1 w } := by
          simp only [labStep, hc, hq, hw, hx, ite_false, hww, List.headD_cons, List.tail_cons,
            ← hv, ← hK]
        rw [h1, h2]
        refine ⟨⟨?_, hlw, fun e' he' => ?_⟩, ?_⟩
        · change l.queue.length = σ.queue.length
          exact hL.queue
        · obtain rfl := (Option.some.inj he').symm
          intro i
          change (Function.update (fun _ => []) 1 K i).length
            = (Function.update (fun _ => []) 1 (v.2.2.filterMap id) i).length
          rcases eq_or_ne i 1 with rfl | hi
          · rw [Function.update_self, Function.update_self]
            exact kidWords_length _ _
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
            rfl
        · have hA1 : Addr s σ.log l.arrivals (w :: lw) l.reads := by
            rwa [hwords, hlq, hww, List.nil_append] at hA
          have h3 : l.queue ++ lw ++ (List.range 2).flatMap (Function.update (fun _ => []) 1 K)
              = lw ++ K := by
            rw [hlq]
            simp [List.range_succ, Function.update_of_ne]
          change Addr s (σ.log ++ List.replicate v.1 x) (l.arrivals ∪ K.toFinset)
            (l.queue ++ lw ++ (List.range 2).flatMap (Function.update (fun _ => []) 1 K))
            (l.reads ++ readsOf s x (σ.log.count x) v.1 w)
          rw [h3]
          exact hA1.visit x (σ.bit x)

/-! ## All steps -/

lemma labRun_succ (H : ℕ) (s : MStacks G) (a : G → Bool) (n : ℕ) :
    labRun H s a (n + 1)
      = (step H s (labRun H s a n).1, labStep H s (labRun H s a n).1 (labRun H s a n).2) := by
  unfold labRun
  rw [Function.iterate_succ_apply']

lemma labRun_fst (H : ℕ) (s : MStacks G) (a : G → Bool) (n : ℕ) :
    (labRun H s a n).1 = stateSeq H s a (Pi.single 0 1) n := by
  unfold stateSeq
  induction n with
  | zero => rfl
  | succ n ih => rw [labRun_succ, Function.iterate_succ_apply', ← ih]

lemma domInv_start (s : MStacks G) (a : G → Bool) :
    DomInv s (start a (Pi.single 0 1), (labStart : Lab G)) := by
  have hw : (start a (Pi.single (0 : G) 1)).waiting.length = 1 := by
    have : ∑ x : G, (Pi.single 0 1 : G → ℕ) x = 1 := by simp
    rw [← this, ← Finset.sum_map_toList]
    simp [start, List.length_flatMap]
  refine ⟨⟨rfl, hw.symm, fun e he => absurd he (by simp [start])⟩, ?_⟩
  have : words (start a (Pi.single (0 : G) 1)) labStart = [[]] := by
    simp [words, curWords, start, labStart]
  dsimp only
  rw [this]
  exact ⟨by simp, by simp [labStart], by simp [labStart], by simp [labStart],
    by simp [labStart], by simp [labStart]⟩

theorem DomReadsPiece_holds : DomReadsPiece := by
  intro link todo G _ _ _ H s a n hH
  have inv : ∀ n, DomInv s (labRun H s a n) := by
    intro n
    induction n with
    | zero => exact domInv_start s a
    | succ n ih =>
      rw [labRun_succ]
      have hσ := labRun_fst H s a n
      cases hc : (labRun H s a n).1.cur with
      | none => exact dom_free hc ih
      | some e =>
        have hG := link G H s a (Pi.single 0 1) n
        have hT := todo G H s a (Pi.single 0 1) n hH
        unfold stateSeq at hσ
        rw [← hσ] at hG hT
        have he : e ∈ allTrees (labRun H s a n).1 := by simp [allTrees, hc]
        exact dom_tree hc (hG.2.2.1 e he).1 (hT.1 e hc).1 ih
  intro σ l
  obtain ⟨hL, hA⟩ := inv n
  exact ⟨labRun_fst H s a n, hL.queue, hL.waiting, hL.todo, hA.nodup, hA.sub, hA.fst, hA.snd,
    hA.read, hA.arr⟩

end Forest
end ArwLongrange
