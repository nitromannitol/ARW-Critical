/-
The records of the exploration with their draws and their numbers in the heap of their tree, and
the invariant which holds along the run (o.470-480): every record took the draw stored with it,
its address and number fit a parent, and in a tree without a deferral every retained jump has its
child or waits in the queue.
-/
import HighDimSeeded.Lower.Proofs.Shared.FreshTree

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace EpochInv

variable {d n : ℕ}

private lemma slot_filter {α : Type*} (q : α → Bool) (x : α) :
    ∀ (l : List α) (i : ℕ), (l.filter q)[i]? = some x ↔
      ∃ s, l[s]? = some x ∧ q x = true ∧ ((l.take s).filter q).length = i := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    by_cases ha : q a = true
    · rw [List.filter_cons_of_pos ha]
      cases i with
      | zero =>
        constructor
        · intro h
          obtain rfl : a = x := by simpa using h
          exact ⟨0, rfl, ha, rfl⟩
        · rintro ⟨s, h1, _, h3⟩
          cases s with
          | zero => simpa using h1
          | succ s => simp [List.filter_cons_of_pos ha] at h3
      | succ i =>
        rw [List.getElem?_cons_succ, ih]
        constructor
        · rintro ⟨s, h1, h2, h3⟩
          exact ⟨s + 1, h1, h2, by simp [List.filter_cons_of_pos ha, h3]⟩
        · rintro ⟨s, h1, h2, h3⟩
          cases s with
          | zero => simp at h3
          | succ s => exact ⟨s, h1, h2, by simpa [List.filter_cons_of_pos ha] using h3⟩
    · rw [List.filter_cons_of_neg ha, ih]
      constructor
      · rintro ⟨s, h1, h2, h3⟩
        exact ⟨s + 1, h1, h2, by simpa [List.filter_cons_of_neg ha] using h3⟩
      · rintro ⟨s, h1, h2, h3⟩
        cases s with
        | zero =>
          obtain rfl : a = x := by simpa using h1
          exact absurd h2 ha
        | succ s => exact ⟨s, h1, h2, by simpa [List.filter_cons_of_neg ha] using h3⟩

private lemma find_key {α β : Type*} [DecidableEq β] (f : α → β) (l : List α)
    (h : (l.map f).Nodup) (a : α) (ha : a ∈ l) :
    l.find? (fun x => decide (f x = f a)) = some a := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨a, ha, by simp⟩ : (l.find? fun x => decide (f x = f a)).isSome)
  have h1 := List.find?_some hb
  rw [decide_eq_true_eq] at h1
  rw [hb, List.inj_on_of_nodup_map h (List.mem_of_find?_eq_some hb) ha h1]

/-! ## The run with the draws and the places in the heap -/

/-- A record with its number in the heap of its tree and the draw which it used. -/
abbrev Ent (d n : ℕ) := Rec d n × ℕ × Drw d

/-- The toppling with a given sleeper before. -/
def outOf (old : Bool) (D : Drw d) : Out d :=
  (old, D.2.1, ((List.finRange 2).take (1 + old.toNat - D.2.1.toNat)).map D.2.2)

private lemma outOf_len (old : Bool) (D : Drw d) : (outOf old D).2.2.length ≤ 2 := by
  unfold outOf
  dsimp only
  rw [List.length_map]
  exact (List.length_take_le' _ _).trans (by simp)

/-- The new bit of the last record at `y`. -/
def lastNew (l : List (Rec d n)) (y : Torus d n) : Option Bool :=
  ((l.filter fun c => decide (c.1 = y)).getLast?).map fun c => c.2.2.2.1

/-- The number in the heap of the address `w`, read off the record of its parent. -/
def qpos (A : List (Ent d n)) (w : Vtx) : ℕ :=
  if w.2 = [] then 0
  else (A.find? fun e => decide (e.1.2.1 = (w.1, w.2.dropLast))).elim 0 fun p =>
    2 * p.2.1 + 1 + (if keptO p.1.2.2 0 = true ∧ w.2.getLast? = some 0 then 0 else 1)

/-- `(y, w)`, at the number `k`, is a child of the entry `p`. -/
def Kid (p : Ent d n) (y : Torus d n) (w : Vtx) (k : ℕ) : Prop :=
  ∃ s j, p.1.2.2.2.2[s]? = some j ∧ j.2 = true ∧ y = tstep p.1.1 j.1 ∧
    w = (p.1.2.1.1, p.1.2.1.2 ++ [rankO p.1.2.2 s]) ∧ k = 2 * p.2.1 + 1 + s

/-- A root, or a child of an entry. -/
def NodeOK (A : List (Ent d n)) (y : Torus d n) (w : Vtx) (k : ℕ) : Prop :=
  (w.2 = [] ∧ k = 0) ∨ ∃ p ∈ A, Kid p y w k

open scoped Classical in
/-- What the move from `P` with the draw `D` adds: an entry, or the number of a tree with a new
deferred delivery. -/
noncomputable def augStep (H : ℕ) (P : Exp d n × List (Rec d n)) (D : Drw d)
    (A : List (Ent d n) × List ℕ) : List (Ent d n) × List ℕ :=
  match P.1.queue with
  | (y, w) :: _ =>
    if P.1.forest then
      if P.1.accepts H y w then
        (A.1 ++ [((y, w, dout (fun _ => D) P.1 y), qpos A.1 w, D)], A.2)
      else (A.1, w.1 :: A.2)
    else A
  | [] => A

/-- The entries and the trees with deferrals after `N` moves. -/
noncomputable def aug (α : Torus d n →₀ ℕ) (H : ℕ) (g : ℕ → Drw d) : ℕ → List (Ent d n) × List ℕ
  | 0 => ([], [])
  | N + 1 => augStep H (stateN α H N g) (g (usedN (stateN α H N g))) (aug α H g N)

private lemma rank_slot (o : Out d) (hl : o.2.2.length ≤ 2) (s : ℕ) (j : (Fin d × Bool) × Bool)
    (hs : o.2.2[s]? = some j) (hj : j.2 = true) :
    (if keptO o 0 = true ∧ rankO o s = 0 then 0 else 1) = s := by
  obtain ⟨o1, o2, l⟩ := o
  dsimp only at hl hs
  match l, s, hl, hs with
  | [], s, _, hs => simp at hs
  | a :: l, 0, _, hs =>
    obtain rfl : a = j := by simpa using hs
    simp [keptO, rankO, hj]
  | [a], s + 1, _, hs => simp at hs
  | [a, b], 1, _, _ => cases ha : a.2 <;> simp [keptO, rankO, ha]
  | [a, b], s + 2, _, hs => simp at hs
  | a :: b :: c :: l, _, hl, _ => simp at hl

theorem qpos_kid (A : List (Ent d n)) (hA : (A.map fun e => e.1.2.1).Nodup) (p : Ent d n)
    (hp : p ∈ A) (hl : p.1.2.2.2.2.length ≤ 2) (y : Torus d n) (w : Vtx) (k : ℕ)
    (h : Kid p y w k) : qpos A w = k := by
  obtain ⟨s, j, hs, hj, _, rfl, rfl⟩ := h
  have e := find_key (fun e : Ent d n => e.1.2.1) A hA p hp
  unfold qpos
  rw [ite_eq_right (by simp)]
  simp only [List.dropLast_concat, List.getLast?_concat, Option.some.injEq, Prod.mk.eta]
  rw [e, Option.elim_some, rank_slot _ hl s j hs hj]

theorem qpos_node (A : List (Ent d n)) (hA : (A.map fun e => e.1.2.1).Nodup)
    (hl : ∀ p ∈ A, p.1.2.2.2.2.length ≤ 2) (y : Torus d n) (w : Vtx) (k : ℕ)
    (h : NodeOK A y w k) : qpos A w = k := by
  rcases h with ⟨h, rfl⟩ | ⟨p, hp, h⟩
  · rw [qpos, ite_eq_left h]
  · exact qpos_kid A hA p hp (hl p hp) y w k h

private lemma qpos_append (A : List (Ent d n)) (x : Ent d n) (y : Torus d n) (w : Vtx) (k : ℕ)
    (h : NodeOK A y w k) : qpos (A ++ [x]) w = qpos A w := by
  rcases h with ⟨h, _⟩ | ⟨p, hp, s, j, _, _, _, rfl, _⟩
  · rw [qpos, qpos, ite_eq_left h, ite_eq_left h]
  · unfold qpos
    rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    simp only [List.dropLast_concat, Prod.mk.eta, List.find?_append]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨p, hp, by simp⟩ :
        (A.find? fun e => decide (e.1.2.1 = p.1.2.1)).isSome)
    rw [hb, Option.some_or]

private lemma node_mono (A : List (Ent d n)) (x : Ent d n) (y : Torus d n) (w : Vtx) (k : ℕ)
    (h : NodeOK A y w k) : NodeOK (A ++ [x]) y w k := by
  rcases h with h | ⟨p, hp, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, List.mem_append_left _ hp, h⟩

/-- The deliveries which an accepted toppling queues. -/
private def kids (y : Torus d n) (w : Vtx) (o : Out d) : List (Torus d n × Vtx) :=
  (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i]))

private lemma mem_kids (y : Torus d n) (w : Vtx) (o : Out d) (q : Torus d n × Vtx) :
    q ∈ kids y w o ↔ ∃ s j, o.2.2[s]? = some j ∧ j.2 = true ∧
      q = (tstep y j.1, (w.1, w.2 ++ [rankO o s])) := by
  unfold kids
  rw [List.mem_mapIdx]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (o.2.2.filter fun j => j.2).length := by simpa [targets] using hi
    obtain ⟨s, hs, hj, hr⟩ := (slot_filter (fun j : (Fin d × Bool) × Bool => j.2) _ _ i).1
      (List.getElem?_eq_getElem hi')
    refine ⟨s, _, hs, hj, ?_⟩
    rw [show rankO o s = i from hr]
    simp [targets]
  · rintro ⟨s, j, hs, hj, rfl⟩
    have h := (slot_filter (fun j : (Fin d × Bool) × Bool => j.2) j o.2.2 (rankO o s)).2
      ⟨s, hs, hj, rfl⟩
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 h
    refine ⟨rankO o s, by simpa [targets] using hi, ?_⟩
    simp [targets, he]

structure Inv (P : Exp d n × List (Rec d n)) (A : List (Ent d n) × List ℕ) : Prop where
  recs : P.2 = A.1.map Prod.fst
  dlen : A.2.length ≤ P.1.defer
  site : ∀ c ∈ P.2, ∀ c' ∈ P.2, c.1 = c'.1 → c.2.1.1 = c'.2.1.1
  recT : ∀ c ∈ P.2, c.2.1.1 < P.1.trees
  queT : P.1.forest = true → ∀ q ∈ P.1.queue, q.2.1 < P.1.trees
  conf : P.1.forest = true → ∀ q ∈ P.1.queue, ∀ c ∈ P.2, c.2.1.1 = q.2.1 →
    lastNew P.2 c.1 = some (decide (P.1.conf c.1 = none))
  old : ∀ j e, A.1[j]? = some e →
    e.1.2.2 = outOf ((lastNew ((A.1.take j).map Prod.fst) e.1.1).getD e.2.2.1) e.2.2
  node : ∀ e ∈ A.1, NodeOK A.1 e.1.1 e.1.2.1 e.2.1
  que : P.1.forest = true → ∀ q ∈ P.1.queue, NodeOK A.1 q.1 q.2 (qpos A.1 q.2)
  srt : ∀ i, ((A.1.filter fun e => decide (e.1.2.1.1 = i)).map (fun e => e.2.1) ++
    if P.1.forest then (P.1.queue.filter fun q => decide (q.2.1 = i)).map fun q => qpos A.1 q.2
    else []).Pairwise (· < ·)
  comp : ∀ i ∉ A.2, ∀ p ∈ A.1, p.1.2.1.1 = i → ∀ (s : ℕ) (j : (Fin d × Bool) × Bool),
    p.1.2.2.2.2[s]? = some j → j.2 = true →
      (∃ e ∈ A.1, e.1.2.1 = (i, p.1.2.1.2 ++ [rankO p.1.2.2 s])) ∨
        (P.1.forest = true ∧
          (tstep p.1.1 j.1, (i, p.1.2.1.2 ++ [rankO p.1.2.2 s])) ∈ P.1.queue)

theorem Inv.len {P : Exp d n × List (Rec d n)} {A : List (Ent d n) × List ℕ}
    (I : Inv P A) : ∀ p ∈ A.1, p.1.2.2.2.2.length ≤ 2 := by
  intro p hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
  rw [I.old j p hj]
  exact outOf_len _ _

private lemma inv_start (α : Torus d n →₀ ℕ) : Inv (dstart (d := d) α) ([], []) := by
  constructor <;> simp [dstart, Exp.start]

open scoped Classical in
private lemma inv_take (H : ℕ) (E : Exp d n) (R : List (Rec d n)) (A : List (Ent d n) × List ℕ)
    (I : Inv (E, R) A) (y : Torus d n) (w : Vtx) (rest : List (Torus d n × Vtx))
    (hq : E.queue = (y, w) :: rest) (hf : E.forest = true) (ha : E.accepts H y w)
    (D : Drw d) (o : Out d) (ho : o = dout (fun _ => D) E y)
    (hacc : E.acc = R.map fun q => (q.1, q.2.1))
    (hnd : ((R ++ [(y, w, o)]).map fun q => q.2.1).Nodup) (cnt : Torus d n → ℕ) :
    Inv ({ E with
        conf := Function.update E.conf y (if o.2.1 then none else some 0), cnt := cnt
        queue := rest ++ kids y w o
        acc := E.acc ++ [(y, w)] }, R ++ [(y, w, o)])
      (A.1 ++ [((y, w, o), qpos A.1 w, D)], A.2) := by
  set x : Ent d n := ((y, w, o), qpos A.1 w, D) with hx
  have hhead : (y, w) ∈ E.queue := by rw [hq]; exact List.mem_cons_self
  have htail : ∀ q ∈ rest, q ∈ E.queue := fun q h => by rw [hq]; exact List.mem_cons_of_mem _ h
  have hR : R = A.1.map Prod.fst := I.recs
  have hA' : ((A.1 ++ [x]).map fun e => e.1.2.1).Nodup := by
    have h : (A.1 ++ [x]).map (fun e => e.1.2.1)
        = (R ++ [(y, w, o)]).map fun q => q.2.1 := by
      rw [hR]
      simp [hx]
    rw [h]
    exact hnd
  have hA : (A.1.map fun e => e.1.2.1).Nodup := by
    rw [List.map_append] at hA'
    exact hA'.of_append_left
  have hat : ∀ c ∈ R, c.1 = y → c.2.1.1 = w.1 := by
    intro c hc h
    refine (ha c.2.1 ?_).1
    rw [hacc, ← h]
    exact List.mem_map_of_mem (f := fun q : Rec d n => (q.1, q.2.1)) hc
  have hold : o = outOf ((lastNew R y).getD D.1) D := by
    have e : o = outOf (if E.used y then decide (E.conf y = none) else D.1) D := by
      rw [ho]
      rfl
    have h : (if E.used y then decide (E.conf y = none) else D.1) = (lastNew R y).getD D.1 := by
      split_ifs with hu
      · obtain ⟨v, hv⟩ := hu
        rw [hacc, List.mem_map] at hv
        obtain ⟨c, hc, hce⟩ := hv
        rw [Prod.mk.injEq] at hce
        have h := I.conf hf (y, w) hhead c hc (hat c hc hce.1)
        dsimp only at h
        rw [hce.1] at h
        rw [h, Option.getD_some]
      · have h : R.filter (fun c => decide (c.1 = y)) = [] := by
          refine List.filter_eq_nil_iff.2 fun c hc h => hu ⟨c.2.1, ?_⟩
          rw [decide_eq_true_eq] at h
          rw [hacc, ← h]
          exact List.mem_map_of_mem (f := fun q : Rec d n => (q.1, q.2.1)) hc
        rw [lastNew, h]
        rfl
    exact e.trans (congrArg (outOf · D) h)
  have hlen : ∀ p ∈ A.1 ++ [x], p.1.2.2.2.2.length ≤ 2 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact I.len p hp
    · rw [List.mem_singleton.1 hp, hx]
      change o.2.2.length ≤ 2
      rw [hold]
      exact outOf_len _ _
  have hxA : x ∈ A.1 ++ [x] := List.mem_append_right _ (List.mem_singleton.2 rfl)
  have hkid : ∀ q ∈ kids y w o, ∃ s j, o.2.2[s]? = some j ∧ j.2 = true ∧
      q.2 = (w.1, w.2 ++ [rankO o s]) ∧ Kid x q.1 q.2 (2 * qpos A.1 w + 1 + s) := by
    intro q h
    obtain ⟨s, j, hs, hj, rfl⟩ := (mem_kids y w o q).1 h
    exact ⟨s, j, hs, hj, rfl, s, j, hs, hj, rfl, rfl, rfl⟩
  have hnodew : NodeOK A.1 y w (qpos A.1 w) := I.que hf (y, w) hhead
  have hqp : ∀ q ∈ rest, qpos (A.1 ++ [x]) q.2 = qpos A.1 q.2 := fun q h =>
    qpos_append A.1 x q.1 q.2 _ (I.que hf q (htail q h))
  have hnew : ∀ c ∈ R ++ [(y, w, o)], c ∈ R ∨ c = (y, w, o) := fun c h => by
    rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.1 h)
  refine
    { recs := ?_, dlen := I.dlen, site := ?_, recT := ?_, queT := ?_, conf := ?_, old := ?_
      node := ?_, que := ?_, srt := ?_, comp := ?_ }
  · dsimp only
    rw [hR]
    simp [hx]
  · intro c hc c' hc' h
    rcases hnew c hc with hc | rfl <;> rcases hnew c' hc' with hc' | rfl
    · exact I.site c hc c' hc' h
    · exact hat c hc h
    · exact (hat c' hc' h.symm).symm
    · rfl
  · intro c hc
    rcases hnew c hc with hc | rfl
    · exact I.recT c hc
    · exact I.queT hf _ hhead
  · intro _ q h
    rcases List.mem_append.1 h with h | h
    · exact I.queT hf q (htail q h)
    · obtain ⟨s, j, _, _, e, _⟩ := hkid q h
      change q.2.1 < E.trees
      rw [e]
      exact I.queT hf _ hhead
  · intro _ q h c hc hct
    change lastNew (R ++ [(y, w, o)]) c.1
      = some (decide (Function.update E.conf y (if o.2.1 then none else some 0) c.1 = none))
    by_cases hy : c.1 = y
    · rw [hy, Function.update_self, lastNew, List.filter_append,
        List.filter_cons_of_pos (by simp), List.filter_nil, List.getLast?_concat]
      cases h : o.2.1 <;> simp [h]
    · rw [Function.update_of_ne hy, lastNew, List.filter_append,
        List.filter_cons_of_neg (by simpa using Ne.symm hy), List.filter_nil, List.append_nil]
      have hcR : c ∈ R := by
        rcases hnew c hc with hc | rfl
        · exact hc
        · exact absurd rfl hy
      obtain ⟨q', hq', ht⟩ : ∃ q' ∈ E.queue, q'.2.1 = q.2.1 := by
        rcases List.mem_append.1 h with h | h
        · exact ⟨q, htail q h, rfl⟩
        · obtain ⟨s, j, _, _, e, _⟩ := hkid q h
          exact ⟨_, hhead, by rw [e]⟩
      exact I.conf hf q' hq' c hcR (hct.trans ht.symm)
  · intro j e h
    change (A.1 ++ [x])[j]? = some e at h
    change e.1.2.2 = outOf ((lastNew (((A.1 ++ [x]).take j).map Prod.fst) e.1.1).getD e.2.2.1) e.2.2
    have hj : j < A.1.length + 1 := by
      have := (List.getElem?_eq_some_iff.1 h).1
      simpa using this
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ hj)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getElem?_append_left hj] at h
      exact I.old j e h
    · rw [List.getElem?_concat_length, Option.some.injEq] at h
      subst h
      rw [List.take_length, ← hR]
      exact hold
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact node_mono _ _ _ _ _ (I.node e he)
    · rw [List.mem_singleton.1 he]
      exact node_mono _ _ _ _ _ hnodew
  · intro _ q h
    rcases List.mem_append.1 h with h | h
    · change NodeOK (A.1 ++ [x]) q.1 q.2 (qpos (A.1 ++ [x]) q.2)
      rw [hqp q h]
      exact node_mono _ _ _ _ _ (I.que hf q (htail q h))
    · obtain ⟨s, j, _, _, _, hk⟩ := hkid q h
      change NodeOK (A.1 ++ [x]) q.1 q.2 (qpos (A.1 ++ [x]) q.2)
      rw [qpos_kid _ hA' x hxA (hlen x hxA) q.1 q.2 _ hk]
      exact Or.inr ⟨x, hxA, hk⟩
  · intro i
    have hs := I.srt i
    change (((A.1 ++ [x]).filter fun e => decide (e.1.2.1.1 = i)).map (fun e => e.2.1) ++
      if E.forest then ((rest ++ kids y w o).filter fun q => decide (q.2.1 = i)).map
        fun q => qpos (A.1 ++ [x]) q.2 else []).Pairwise (· < ·)
    change (((A.1.filter fun e => decide (e.1.2.1.1 = i)).map (fun e => e.2.1) ++
      if E.forest then (E.queue.filter fun q => decide (q.2.1 = i)).map
        fun q => qpos A.1 q.2 else []).Pairwise (· < ·)) at hs
    rw [ite_eq_left hf] at hs ⊢
    rw [hq] at hs
    have e1 : (rest.filter fun q => decide (q.2.1 = i)).map (fun q => qpos (A.1 ++ [x]) q.2)
        = (rest.filter fun q => decide (q.2.1 = i)).map fun q => qpos A.1 q.2 :=
      List.map_congr_left fun q h => hqp q (List.mem_filter.1 h).1
    rw [List.filter_append, List.filter_append, List.map_append, List.map_append, e1]
    by_cases hi : w.1 = i
    swap
    · have e2 : (kids y w o).filter (fun q => decide (q.2.1 = i)) = [] :=
        List.filter_eq_nil_iff.2 fun q h => by
          obtain ⟨s, j, _, _, e, _⟩ := hkid q h
          rw [e]
          simpa using hi
      rw [List.filter_cons_of_neg (by simpa [hx] using hi), e2]
      rw [List.filter_cons_of_neg (by simpa using hi)] at hs
      simpa using hs
    have e2 : (kids y w o).filter (fun q => decide (q.2.1 = i)) = kids y w o :=
      List.filter_eq_self.2 fun q h => by
        obtain ⟨s, j, _, _, e, _⟩ := hkid q h
        rw [e]
        simpa using hi
    have e3 : [x].filter (fun e => decide (e.1.2.1.1 = i)) = [x] :=
      List.filter_eq_self.2 fun e he => by
        rw [List.mem_singleton.1 he]
        simpa [hx] using hi
    rw [List.filter_cons_of_pos (by simpa using hi), List.map_cons] at hs
    rw [e2, e3, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
      ← List.cons_append, ← List.append_assoc]
    set k := qpos A.1 w with hk
    set L1 := (A.1.filter fun e => decide (e.1.2.1.1 = i)).map (fun e => e.2.1) with hL1
    set L2 := (rest.filter fun q => decide (q.2.1 = i)).map fun q => qpos A.1 q.2 with hL2
    change (L1 ++ k :: L2 ++ (kids y w o).map fun q => qpos (A.1 ++ [x]) q.2).Pairwise (· < ·)
    have hsmall : ∀ a ∈ L1 ++ k :: L2, a < 2 * k + 1 := by
      intro a ha
      rw [List.pairwise_append] at hs
      rcases List.mem_append.1 ha with ha | ha
      · have := hs.2.2 a ha k List.mem_cons_self
        omega
      rcases List.mem_cons.1 ha with rfl | ha
      · omega
      have hka : k < a := (List.pairwise_cons.1 hs.2.1).1 a ha
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_filter, decide_eq_true_eq] at hqm
      rcases I.que hf q (htail q hqm.1) with ⟨_, h0⟩ | ⟨p, hp, hkd⟩
      · omega
      obtain ⟨s, j, hsj, _, _, hw, hpos⟩ := hkd
      have hpi : p.1.2.1.1 = i := by
        rw [← hqm.2, hw]
      have hpk : p.2.1 < k :=
        hs.2.2 p.2.1 (List.mem_map_of_mem (List.mem_filter.2 ⟨hp, by simpa using hpi⟩))
          k List.mem_cons_self
      have hs2 : s < 2 :=
        lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hsj).1 (I.len p hp)
      omega
    have hkq : ∀ a ∈ (kids y w o).map fun q => qpos (A.1 ++ [x]) q.2, 2 * k + 1 ≤ a := by
      intro a ha
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, j, _, _, _, hkd⟩ := hkid q hqm
      rw [qpos_kid _ hA' x hxA (hlen x hxA) q.1 q.2 _ hkd]
      omega
    refine List.pairwise_append.2 ⟨hs, ?_, fun a ha b hb =>
      lt_of_lt_of_le (hsmall a ha) (hkq b hb)⟩
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro a b ha' hb' hab
    have hb2 : b < 2 := by
      have h : (kids y w o).length ≤ o.2.2.length := by
        simp [kids, targets, List.length_filter_le]
      exact lt_of_lt_of_le hb' (h.trans (hlen x hxA))
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 1 := by omega
    have h2 : 2 ≤ (o.2.2.filter fun j => j.2).length := by
      have h := hb'
      simp [kids, targets] at h
      omega
    have h0 : keptO o 0 = true := by
      have hl2 : o.2.2.length ≤ 2 := hlen x hxA
      have hl3 := h2.trans (List.length_filter_le _ _)
      obtain ⟨j0, j1, hj⟩ := List.length_eq_two.1 (le_antisymm hl2 hl3)
      rw [hj] at h2
      unfold keptO
      rw [hj]
      cases h : j0.2 <;> cases h' : j1.2 <;> simp [h, h'] at h2 ⊢
    have e : ∀ (m : ℕ) (hm : m < (kids y w o).length),
        qpos (A.1 ++ [x]) (kids y w o)[m].2
          = 2 * k + 1 + (if keptO o 0 = true ∧ m = 0 then 0 else 1) := by
      intro m hm
      have e2 : (kids y w o)[m].2 = (w.1, w.2 ++ [m]) := by simp [kids]
      have ef := find_key (fun e : Ent d n => e.1.2.1) _ hA' x hxA
      have ew : x.1.2.1 = w := rfl
      rw [e2, qpos, ite_eq_right (by simp)]
      simp only [List.dropLast_concat, List.getLast?_concat, Option.some.injEq, Prod.mk.eta]
      rw [ew] at ef
      rw [ef]
      rfl
    rw [e 0 ha', e 1 hb', ite_eq_left ⟨h0, rfl⟩, ite_eq_right (by simp)]
    omega
  · intro i hi p hp hpi s j hs hj
    change p ∈ A.1 ++ [x] at hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases I.comp i hi p hp hpi s j hs hj with ⟨e, he, h⟩ | ⟨_, h⟩
      · exact Or.inl ⟨e, List.mem_append_left _ he, h⟩
      · change _ ∈ E.queue at h
        rw [hq, List.mem_cons] at h
        rcases h with h | h
        · exact Or.inl ⟨x, hxA, (congrArg Prod.snd h).symm⟩
        · exact Or.inr ⟨hf, List.mem_append_left _ h⟩
    · rw [List.mem_singleton.1 hp] at hpi hs ⊢
      refine Or.inr ⟨hf, List.mem_append_right _ ((mem_kids y w o _).2 ⟨s, j, hs, hj, ?_⟩)⟩
      have h : w.1 = i := hpi
      rw [← h]

private lemma inv_drop (E : Exp d n) (R : List (Rec d n)) (A : List (Ent d n) × List ℕ)
    (I : Inv (E, R) A) (y : Torus d n) (w : Vtx) (rest : List (Torus d n × Vtx))
    (hq : E.queue = (y, w) :: rest) (hf : E.forest = true) :
    Inv ({ E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 }, R)
      (A.1, w.1 :: A.2) := by
  have htail : ∀ q ∈ rest, q ∈ E.queue := fun q h => by rw [hq]; exact List.mem_cons_of_mem _ h
  refine
    { recs := I.recs, dlen := Nat.succ_le_succ I.dlen, site := I.site, recT := I.recT
      queT := fun _ q h => I.queT hf q (htail q h)
      conf := fun _ q h => I.conf hf q (htail q h), old := I.old, node := I.node
      que := fun _ q h => I.que hf q (htail q h), srt := ?_, comp := ?_ }
  · intro i
    refine (I.srt i).sublist ((List.Sublist.refl _).append ?_)
    change (if E.forest then (rest.filter fun q => decide (q.2.1 = i)).map fun q => qpos A.1 q.2
      else []).Sublist (if E.forest then (E.queue.filter fun q => decide (q.2.1 = i)).map
        fun q => qpos A.1 q.2 else [])
    rw [ite_eq_left hf, ite_eq_left hf, hq]
    exact ((List.sublist_cons_self _ _).filter _).map _
  · intro i hi p hp hpi s j hs hj
    rw [List.mem_cons, not_or] at hi
    rcases I.comp i hi.2 p hp hpi s j hs hj with h | ⟨_, h⟩
    · exact Or.inl h
    · change _ ∈ E.queue at h
      rw [hq, List.mem_cons] at h
      rcases h with h | h
      · exact absurd (congrArg (fun q => q.2.1) h) hi.1
      · exact Or.inr ⟨hf, h⟩

/-- A move outside a forest which keeps the records. -/
private lemma inv_late (E : Exp d n) (R : List (Rec d n)) (A : List (Ent d n) × List ℕ)
    (I : Inv (E, R) A) (hf : E.forest = false ∨ E.queue = []) (E' : Exp d n)
    (hf' : E'.forest = false) (ht : E'.trees = E.trees) (hd : E'.defer = E.defer) :
    Inv (E', R) A := by
  have no : ∀ {P : Prop}, E'.forest = true → P := fun h => absurd (h.symm.trans hf') (by decide)
  refine
    { recs := I.recs, dlen := by simpa only [hd] using I.dlen, site := I.site
      recT := by simpa only [ht] using I.recT, queT := fun h => no h, conf := fun h => no h
      old := I.old, node := I.node, que := fun h => no h, srt := ?_, comp := ?_ }
  · intro i
    dsimp only
    rw [hf', ite_eq_right Bool.false_ne_true, List.append_nil]
    exact (I.srt i).sublist (List.sublist_append_left _ _)
  · intro i hi p hp hpi s j hs hj
    rcases I.comp i hi p hp hpi s j hs hj with h | ⟨h1, h2⟩
    · exact Or.inl h
    · rcases hf with hf | hf
      · exact absurd (h1.symm.trans hf) (by simp)
      · dsimp only at h2
        rw [hf] at h2
        exact absurd h2 List.not_mem_nil

private lemma inv_grow (E : Exp d n) (R : List (Rec d n)) (A : List (Ent d n) × List ℕ)
    (I : Inv (E, R) A) (hf : E.forest = false) (L : List (Torus d n)) (E' : Exp d n)
    (hf' : E'.forest = true) (hq : E'.queue = L.mapIdx fun i y => (y, (E.trees + i, [])))
    (ht : E'.trees = E.trees + L.length) (hd : E'.defer = E.defer) : Inv (E', R) A := by
  have hC : ∀ q ∈ E'.queue, q.2.2 = [] ∧ E.trees ≤ q.2.1 ∧ q.2.1 < E.trees + L.length := by
    intro q h
    rw [hq] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
    exact ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  refine
    { recs := I.recs, dlen := by simpa only [hd] using I.dlen, site := I.site
      recT := fun c h => by
        rw [ht]
        exact Nat.lt_add_right _ (I.recT c h)
      queT := fun _ q h => by
        rw [ht]
        exact (hC q h).2.2
      conf := fun _ q h c hc hct => ?_, old := I.old, node := I.node
      que := fun _ q h => ?_, srt := ?_, comp := ?_ }
  · have h1 := I.recT c hc
    have h2 := (hC q h).2.1
    dsimp only at h1
    omega
  · exact Or.inl ⟨(hC q h).1, by rw [qpos, ite_eq_left (hC q h).1]⟩
  · intro i
    dsimp only
    rw [ite_eq_left hf']
    have h0 := (I.srt i)
    dsimp only at h0
    rw [hf, ite_eq_right Bool.false_ne_true, List.append_nil] at h0
    set Q := E'.queue.filter fun q => decide (q.2.1 = i) with hQ
    have hQm : ∀ q ∈ Q, q ∈ E'.queue ∧ q.2.1 = i := fun q h => by
      rw [hQ, List.mem_filter, decide_eq_true_eq] at h
      exact h
    have hnd : (E'.queue.map fun q => q.2.1).Nodup := by
      have e : E'.queue.map (fun q => q.2.1) = (List.range L.length).map (E.trees + ·) := by
        rw [hq]
        refine List.ext_getElem (by simp) fun m h1 h2 => ?_
        simp
      rw [e]
      exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
    have h1 : Q.length ≤ 1 := by
      have h2 : (Q.map fun q => q.2.1).Nodup := hnd.sublist (List.filter_sublist.map _)
      match Q, hQm, h2 with
      | [], _, _ => simp
      | [_], _, _ => simp
      | a :: b :: _, hm, h2 =>
        have ha := (hm a List.mem_cons_self).2
        have hb := (hm b (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp [ha, hb] at h2
    refine List.pairwise_append.2 ⟨h0, ?_, fun a ha b hb => ?_⟩
    · match Q, h1 with
      | [], _ => simp
      | [_], _ => simp
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 hb
      rw [List.mem_filter, decide_eq_true_eq] at hp
      obtain ⟨hqm, hqi⟩ := hQm q hqm
      have h2 := I.recT p.1 (by
        change p.1 ∈ R
        rw [show R = A.1.map Prod.fst from I.recs]
        exact List.mem_map_of_mem hp.1)
      have h3 := (hC q hqm).2.1
      dsimp only at h2
      omega
  · intro i hi p hp hpi s j hs hj
    rcases I.comp i hi p hp hpi s j hs hj with h | ⟨h, _⟩
    · exact Or.inl h
    · exact absurd (h.symm.trans hf) (by simp)

open scoped Classical in
private lemma inv_step (H : ℕ) (P : Exp d n × List (Rec d n)) (A : List (Ent d n) × List ℕ)
    (I : Inv P A) (D : Drw d) (hacc : P.1.acc = P.2.map fun q => (q.1, q.2.1))
    (hnd : ((dstep (fun _ => D) H P).2.map fun q => q.2.1).Nodup) :
    Inv (dstep (fun _ => D) H P) (augStep H P D A) := by
  obtain ⟨E, R⟩ := P
  rcases hq : E.queue with _ | ⟨⟨y, w⟩, rest⟩
  · simp only [dstep, augStep, hq]
    split_ifs with hf hb
    · exact inv_late E R A I (Or.inr hq) _ rfl rfl rfl
    · exact I
    · exact inv_grow E R A I (by simpa using hf) E.bdry.dedup _ rfl rfl rfl rfl
  · by_cases hf : E.forest = true
    · by_cases ha : E.accepts H y w
      · simp only [dstep, augStep, hq, ite_eq_left hf, ite_eq_left ha] at hnd ⊢
        exact inv_take H E R A I y w rest hq hf ha D _ rfl hacc hnd _
      · simp only [dstep, augStep, hq, ite_eq_left hf, ite_eq_right ha]
        exact inv_drop E R A I y w rest hq hf
    · simp only [dstep, augStep, hq, ite_eq_right hf]
      have hf' : E.forest = false := by simpa using hf
      exact inv_late E R A I (Or.inl hf') _ hf' rfl rfl

theorem inv_run (hRec : RecordStmt) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H)
    (g : ℕ → Drw d) : ∀ N, Inv (stateN α H N g) (aug α H g N) := by
  intro N
  induction N with
  | zero => exact inv_start α
  | succ N ih =>
    have e : stateN α H (N + 1) g
        = dstep (fun _ => g (usedN (stateN α H N g))) H (stateN α H N g) := by
      rw [stateN_succ]
      exact dstep_congr (fun _ => g (usedN (stateN α H N g))) g H _ rfl
    have h2 := (hRec d n α H hH g (N + 1)).2.2.1
    change ((stateN α H (N + 1) g).2.map fun q => q.2.1).Nodup at h2
    rw [e] at h2 ⊢
    exact inv_step H _ _ ih _ (hRec d n α H hH g N).1 h2

end EpochInv

end ArwHighDim.Seeded.Lower.LowerCut
