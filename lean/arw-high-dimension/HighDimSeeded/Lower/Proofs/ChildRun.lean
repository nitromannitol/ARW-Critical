/-
The run: one move changes the sum of the potentials of the complete records only through one
record, the ancestor `H` generations above the delivery. A record is complete when no delivery
below it to a relative depth smaller than `H` waits in the queue; its potential is zero when it
becomes complete.
-/
import HighDimSeeded.Lower.Proofs.ChildPot
import HighDimSeeded.Lower.Proofs.ChildPotStmt
import HighDimSeeded.Lower.Proofs.Shared.EpochInv
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.VLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open ArwHighDim.Seeded.Init (RForest rexp rcanon rpos rnode radd rpending emb)
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildRun

open ChildPot EpochInv

variable {d n : ℕ}

/-! ## Names, heap numbers -/

/-- The name of the child of `v` through the slot `s`. -/
def childName (v : Rec d n) (s : ℕ) : Vtx := (v.2.1.1, v.2.1.2 ++ [rankO v.2.2 s])

/-- The address `u` lies below `q`, or is its address. -/
def Below (q : Rec d n) (u : Vtx) : Prop := u.1 = q.2.1.1 ∧ q.2.1.2 <+: u.2

lemma two_parent {k : ℕ} (hk : k ≠ 0) :
    2 * parent k + 1 + childNo k = k ∧ childNo k < 2 := by
  unfold parent childNo
  omega

lemma keptO_iff (o : Out d) (s : ℕ) : keptO o s = true ↔ ∃ j, o.2.2[s]? = some j ∧ j.2 = true := by
  unfold keptO
  cases h : o.2.2[s]? <;> simp

lemma slot_lt {o : Out d} (hl : o.2.2.length ≤ 2) {s : ℕ} (h : keptO o s = true) : s < 2 := by
  obtain ⟨j, hj, _⟩ := (keptO_iff o s).1 h
  obtain ⟨hs, _⟩ := List.getElem?_eq_some_iff.1 hj
  omega

/-- Two kept slots with the same rank are equal. -/
lemma rank_inj (o : Out d) {s s' : ℕ} (hs : s < 2) (hs' : s' < 2) (h : keptO o s = true)
    (h' : keptO o s' = true) (e : rankO o s = rankO o s') : s = s' := by
  obtain ⟨o1, o2, l⟩ := o
  rw [keptO_iff] at h h'
  unfold rankO at e
  dsimp only at h h' e
  match l, h, h', e with
  | [], h, _, _ => simp at h
  | a :: l, h, h', e =>
    interval_cases s <;> interval_cases s'
    · rfl
    · obtain ⟨j, hj, hj2⟩ := h
      obtain rfl : a = j := by simpa using hj
      simp [hj2] at e
    · obtain ⟨j, hj, hj2⟩ := h'
      obtain rfl : a = j := by simpa using hj
      simp [hj2] at e
    · rfl

lemma rank_lt (o : Out d) (s : ℕ) (h : keptO o s = true) :
    rankO o s < (o.2.2.filter fun j => j.2).length := by
  obtain ⟨j, hj, hj2⟩ := (keptO_iff o s).1 h
  obtain ⟨hs, he⟩ := List.getElem?_eq_some_iff.1 hj
  have e : o.2.2 = o.2.2.take s ++ j :: o.2.2.drop (s + 1) := by
    rw [← he, ← List.drop_eq_getElem_cons hs, List.take_append_drop]
  unfold rankO
  conv_rhs => rw [e]
  rw [List.filter_append, List.filter_cons_of_pos hj2, List.length_append, List.length_cons]
  omega

/-! ## The invariant of the draws, at the records -/

section Ent

variable {P : Exp d n × List (Rec d n)} {A : List (Ent d n) × List ℕ}

lemma names_nodup (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup) :
    (A.1.map fun e => e.1.2.1).Nodup := by
  rw [I.recs, List.map_map] at hN
  exact hN

lemma rec_inj (hN : (P.2.map fun q => q.2.1).Nodup) {u v : Rec d n} (hu : u ∈ P.2)
    (hv : v ∈ P.2) (h : u.2.1 = v.2.1) : u = v :=
  List.inj_on_of_nodup_map hN hu hv h

lemma ent_of_rec (I : EpochInv.Inv P A) {c : Rec d n} (hc : c ∈ P.2) : ∃ e ∈ A.1, e.1 = c := by
  rw [I.recs, List.mem_map] at hc
  exact hc

lemma rec_of_ent (I : EpochInv.Inv P A) {e : Ent d n} (he : e ∈ A.1) : e.1 ∈ P.2 := by
  rw [I.recs]
  exact List.mem_map.2 ⟨e, he, rfl⟩

lemma gen_ent (I : EpochInv.Inv P A) : ∀ e ∈ A.1, gen e.2.1 = e.1.2.1.2.length := by
  suffices h : ∀ m, ∀ e ∈ A.1, e.1.2.1.2.length = m → gen e.2.1 = m from
    fun e he => h _ e he rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro e he hm
    rcases I.node e he with ⟨h0, hk⟩ | ⟨p, hp, s, j, hs, _, _, hw, hk⟩
    · rw [hk, ← hm, h0]
      simp [gen]
    · have hs2 : s < 2 := by
        have h1 := I.len p hp
        obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.1 hs
        omega
      have h3 : e.1.2.1.2.length = p.1.2.1.2.length + 1 := by
        rw [hw]
        simp
      rw [hk, VStep.gen_child _ _ hs2, ih p.1.2.1.2.length (by omega) p hp rfl]
      omega

lemma gen_node (I : EpochInv.Inv P A) {y : Torus d n} {w : Vtx} {k : ℕ}
    (h : NodeOK A.1 y w k) : gen k = w.2.length := by
  rcases h with ⟨h0, hk⟩ | ⟨p, hp, s, j, hs, _, _, hw, hk⟩
  · rw [hk, h0]
    simp [gen]
  · have hs2 : s < 2 := by
      have h1 := I.len p hp
      obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.1 hs
      omega
    rw [hk, VStep.gen_child _ _ hs2, gen_ent I p hp, hw]
    simp

lemma pos_ent (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup) {e : Ent d n}
    (he : e ∈ A.1) : qpos A.1 e.1.2.1 = e.2.1 :=
  qpos_node A.1 (names_nodup I hN) I.len _ _ _ (I.node e he)

lemma child_pos (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup) {ev : Ent d n}
    (hv : ev ∈ A.1) {s : ℕ} (hs : keptO ev.1.2.2 s = true) :
    qpos A.1 (childName ev.1 s) = 2 * ev.2.1 + 1 + s := by
  obtain ⟨j, hj, hj2⟩ := (keptO_iff _ _).1 hs
  exact qpos_kid A.1 (names_nodup I hN) ev hv (I.len ev hv) (tstep ev.1.1 j.1) _ _
    ⟨s, j, hj, hj2, rfl, rfl, rfl⟩

lemma childR_some {l : List (Rec d n)} {v c : Rec d n} {s : ℕ} (h : childR l v s = some c) :
    keptO v.2.2 s = true ∧ c ∈ l ∧ c.2.1 = childName v s := by
  unfold childR at h
  split_ifs at h with hk
  have e := List.find?_some h
  rw [decide_eq_true_eq] at e
  exact ⟨hk, List.mem_of_find?_eq_some h, e⟩

/-- The record at the heap number `k` below the entry `e` sits at the number `sub e k`. -/
lemma heap_ent (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup) {e : Ent d n}
    (he : e ∈ A.1) : ∀ k v, heapR P.2 e.1 k = some v →
      ∃ ev ∈ A.1, ev.1 = v.1 ∧ ev.2.1 = VStep.sub e.2.1 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    rcases k with _ | k
    · rw [heapR] at hv
      obtain rfl := (Option.some.inj hv).symm
      exact ⟨e, he, rfl, (VStep.sub_zero _).symm⟩
    rw [heapR] at hv
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨eu, heu, e1, e2⟩ := ih (parent (k + 1)) (by unfold parent; omega) u hu
    obtain ⟨hk, hcm, hcn⟩ := childR_some hc
    obtain ⟨ec, hec, rfl⟩ := ent_of_rec I hcm
    refine ⟨ec, hec, rfl, ?_⟩
    rw [← e1] at hk hcn
    have h1 := child_pos I hN heu hk
    rw [← hcn, pos_ent I hN hec] at h1
    obtain ⟨h2, h3⟩ := two_parent (k := k + 1) (by omega)
    rw [h1, e2, ← VStep.sub_child _ _ _ h3, h2]

lemma name_pos (I : EpochInv.Inv P A) (hN : (P.2.map fun q => q.2.1).Nodup) {e : Ent d n}
    (he : e ∈ A.1) {k : ℕ} (hk : k ≠ 0) {u : Vtx} (h : nameAt P.2 e.1 k = some u) :
    qpos A.1 u = VStep.sub e.2.1 k := by
  unfold nameAt at h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hkept
  obtain rfl := Option.some.inj h
  obtain ⟨ev, hev, e1, e2⟩ := heap_ent I hN he _ v hv
  rw [← e1] at hkept
  have h1 := child_pos I hN hev hkept
  obtain ⟨h2, h3⟩ := two_parent hk
  change qpos A.1 (childName v.1 (childNo k)) = _
  rw [← e1, h1, e2, ← VStep.sub_child _ _ _ h3, h2]

/-! ### The queue is in breadth-first order -/

lemma bfs_rec (I : EpochInv.Inv P A) (hf : P.1.forest = true) {e : Ent d n} (he : e ∈ A.1)
    {x : Torus d n × Vtx} (hx : x ∈ P.1.queue) (h : e.1.2.1.1 = x.2.1) :
    e.2.1 < qpos A.1 x.2 ∧ e.1.2.1.2.length ≤ x.2.2.length := by
  have hs := I.srt e.1.2.1.1
  rw [ite_eq_left hf, List.pairwise_append] at hs
  have h1 : e.2.1 < qpos A.1 x.2 :=
    hs.2.2 _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp⟩, rfl⟩) _
      (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using h.symm⟩, rfl⟩)
  refine ⟨h1, ?_⟩
  rw [← gen_ent I e he, ← gen_node I (I.que hf x hx)]
  exact VLawAux.gen_mono h1.le

lemma bfs_head (I : EpochInv.Inv P A) (hf : P.1.forest = true) {y : Torus d n} {w : Vtx}
    {rest : List (Torus d n × Vtx)} (hq : P.1.queue = (y, w) :: rest) {x : Torus d n × Vtx}
    (hx : x ∈ rest) (h : w.1 = x.2.1) :
    qpos A.1 w < qpos A.1 x.2 ∧ w.2.length ≤ x.2.2.length := by
  have hs := I.srt w.1
  rw [ite_eq_left hf, List.pairwise_append] at hs
  have h2 := hs.2.1
  rw [hq, List.filter_cons_of_pos (by simp), List.map_cons, List.pairwise_cons] at h2
  have h1 : qpos A.1 w < qpos A.1 x.2 :=
    h2.1 _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using h.symm⟩, rfl⟩)
  refine ⟨h1, ?_⟩
  have hm : (y, w) ∈ P.1.queue := by
    rw [hq]
    exact List.mem_cons_self ..
  rw [← gen_node I (I.que hf (y, w) hm),
    ← gen_node I (I.que hf x (by rw [hq]; exact List.mem_cons_of_mem _ hx))]
  exact VLawAux.gen_mono h1.le

end Ent

/-! ## Complete records -/

/-- No delivery below `q` to a relative depth smaller than `H` waits in the queue. -/
def Complete (H : ℕ) (P : Exp d n × List (Rec d n)) (q : Rec d n) : Prop :=
  P.1.forest = true → ∀ x ∈ P.1.queue, Below q x.2 → q.2.1.2.length + H ≤ x.2.2.length

/-- Every retained jump of a vertex at relative depth `H - 1` waits in the queue. -/
def Slots (H : ℕ) (P : Exp d n × List (Rec d n)) (q : Rec d n) : Prop :=
  ∀ v ∈ P.2, Below q v.2.1 → v.2.1.2.length + 1 = q.2.1.2.length + H →
    ∀ s, keptO v.2.2 s = true → ∃ x ∈ P.1.queue, x.2 = childName v s

/-- No record below `q` at relative depth `H` or more. -/
def Shallow (H : ℕ) (P : Exp d n × List (Rec d n)) (q : Rec d n) : Prop :=
  ∀ v ∈ P.2, Below q v.2.1 → v.2.1.2.length < q.2.1.2.length + H

/-- The properties of a state of the run which are used. -/
structure St (H : ℕ) (P : Exp d n × List (Rec d n)) : Prop where
  inv : ∃ A, EpochInv.Inv P A
  nodup : (P.2.map fun q => q.2.1).Nodup
  par : ∀ c ∈ P.2, c.2.1.2 ≠ [] → ∃ q ∈ P.2, isChild q c = true
  acc : P.1.acc = P.2.map fun q => (q.1, q.2.1)
  que : QueueInv P
  isState : ∀ q ∈ P.2, IsState (stateR H P.2 q)
  slots : ∀ q ∈ P.2, ¬ Complete H P q → Slots H P q

/-- The ancestors of a record are records. -/
lemma closure {l : List (Rec d n)}
    (hp : ∀ c ∈ l, c.2.1.2 ≠ [] → ∃ q ∈ l, isChild q c = true) {v : Rec d n} (hv : v ∈ l)
    {a : List ℕ} (ha : a <+: v.2.1.2) : ∃ u ∈ l, u.2.1 = (v.2.1.1, a) := by
  suffices h : ∀ m, ∀ v ∈ l, v.2.1.2.length = m → a <+: v.2.1.2 → ∃ u ∈ l, u.2.1 = (v.2.1.1, a)
    from h _ v hv rfl ha
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv hm ha
    by_cases he : a = v.2.1.2
    · exact ⟨v, hv, by rw [he]⟩
    have h1 : a.length < v.2.1.2.length :=
      lt_of_le_of_ne ha.length_le fun h => he (ha.eq_of_length h)
    have hne : v.2.1.2 ≠ [] := by
      intro h
      rw [h] at h1
      simp at h1
    obtain ⟨u, hu, hc⟩ := hp v hv hne
    rw [isChild, decide_eq_true_eq] at hc
    obtain ⟨hc1, _, hc3⟩ := hc
    have h2 : a <+: u.2.1.2 := by
      rw [← hc3, List.dropLast_eq_take]
      exact List.prefix_take_iff.2 ⟨ha, by omega⟩
    have h3 : u.2.1.2.length < m := by
      rw [← hm, ← hc3, List.length_dropLast]
      omega
    obtain ⟨z, hz, ez⟩ := ih _ h3 u hu rfl h2
    exact ⟨z, hz, by rw [ez, hc1]⟩

/-! ## The three kinds of move with a non-empty queue -/

lemma step_accept (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) {y : Torus d n}
    {w : Vtx} {rest : List (Torus d n × Vtx)} (hq : P.1.queue = (y, w) :: rest)
    (hf : P.1.forest = true) (ha : P.1.accepts H y w) :
    (dstep g H P).2 = P.2 ++ [(y, w, dout g P.1 y)] ∧
      (dstep g H P).1.queue = rest ++ (targets y (dout g P.1 y)).mapIdx
        (fun i z => (z, (w.1, w.2 ++ [i]))) ∧
      (dstep g H P).1.forest = true ∧ (dstep g H P).1.defer = P.1.defer := by
  simp [dstep, hq, hf, ha]

lemma step_reject (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) {y : Torus d n}
    {w : Vtx} {rest : List (Torus d n × Vtx)} (hq : P.1.queue = (y, w) :: rest)
    (hf : P.1.forest = true) (ha : ¬ P.1.accepts H y w) :
    (dstep g H P).2 = P.2 ∧ (dstep g H P).1.queue = rest ∧
      (dstep g H P).1.forest = true ∧ (dstep g H P).1.defer = P.1.defer + 1 := by
  simp [dstep, hq, hf, ha]

lemma mem_new {y : Torus d n} {w : Vtx} {o : Out d} {x : Torus d n × Vtx}
    (hx : x ∈ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i]))) :
    ∃ i, x.2 = (w.1, w.2 ++ [i]) := by
  obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 hx
  exact ⟨i, rfl⟩

lemma new_of_kept (y : Torus d n) (w : Vtx) (o : Out d) (s : ℕ) (h : keptO o s = true) :
    ∃ x ∈ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i])),
      x.2 = childName (y, w, o) s := by
  have hl : rankO o s < (targets y o).length := by
    unfold targets
    rw [List.length_map]
    exact rank_lt o s h
  exact ⟨_, List.mem_mapIdx.2 ⟨rankO o s, hl, rfl⟩, rfl⟩

/-- A complete record stays complete. -/
lemma complete_step (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) (S : St H P)
    (hN' : ((dstep g H P).2.map fun q => q.2.1).Nodup) (q : Rec d n) (hq : q ∈ P.2)
    (hc : Complete H P q) : Complete H (dstep g H P) q := by
  classical
  obtain ⟨A, I⟩ := S.inv
  intro hf' x hx hb
  rcases hQ : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · by_cases hf : P.1.forest = true
    · simp [dstep, hQ, hf] at hf'
    by_cases hbd : P.1.bdry = []
    · simp [dstep, hQ, hf, hbd] at hf'
    have e : (dstep g H P).1.queue
        = P.1.bdry.dedup.mapIdx fun i y => (y, (P.1.trees + i, [])) := by
      simp [dstep, hQ, hf, hbd]
    rw [e] at hx
    obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 hx
    have h1 := I.recT q hq
    have h2 : P.1.trees + i = q.2.1.1 := hb.1
    omega
  by_cases hf : P.1.forest = true
  swap
  · simp [dstep, hQ, hf] at hf'
  have hmem : ∀ z ∈ rest, z ∈ P.1.queue := fun z hz => by
    rw [hQ]
    exact List.mem_cons_of_mem _ hz
  by_cases ha : P.1.accepts H y w
  swap
  · rw [(step_reject g H P hQ hf ha).2.1] at hx
    exact hc hf x (hmem x hx) hb
  obtain ⟨e1, e2, _, _⟩ := step_accept g H P hQ hf ha
  rw [e2, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hc hf x (hmem x hx) hb
  obtain ⟨i, hi⟩ := mem_new hx
  rw [hi] at hb ⊢
  obtain ⟨h1, h2⟩ := hb
  rcases List.prefix_concat_iff.1 h2 with h2 | h2
  · exfalso
    have hne : q.2.1.2 ≠ [] := by
      rw [h2]
      simp
    obtain ⟨u, hu, hcu⟩ := S.par q hq hne
    rw [isChild, decide_eq_true_eq] at hcu
    have h3 : u.2.1 = w := by
      refine Prod.ext (hcu.1.symm.trans h1.symm) ?_
      rw [← hcu.2.2, h2]
      simp
    rw [e1, List.map_append, List.nodup_append] at hN'
    exact hN'.2.2 w (List.mem_map.2 ⟨u, hu, h3⟩) w (by simp) rfl
  · have h3 := hc hf (y, w) (by rw [hQ]; exact List.mem_cons_self ..) ⟨h1, h2⟩
    simp only [List.length_append, List.length_singleton] at h3 ⊢
    omega

/-- A record which was not complete before the move, or did not exist, has all its vertices of
relative depth `H` in the queue. -/
lemma shape_step (g : ℕ → Drw d) (H : ℕ) (hH : 1 ≤ H) (P : Exp d n × List (Rec d n))
    (S : St H P) (hN' : ((dstep g H P).2.map fun q => q.2.1).Nodup) (q : Rec d n)
    (hq' : q ∈ (dstep g H P).2) (hB : q ∈ P.2 → ¬ Complete H P q) :
    Shallow H (dstep g H P) q ∧ Slots H (dstep g H P) q := by
  classical
  obtain ⟨A, I⟩ := S.inv
  by_cases hm : q ∈ P.2
  · have hnc := hB hm
    unfold Complete at hnc
    push Not at hnc
    obtain ⟨hf, x, hx, hxb, hxl⟩ := hnc
    have hrec : ∀ v ∈ P.2, Below q v.2.1 → v.2.1.2.length < q.2.1.2.length + H := by
      intro v hv hvb
      obtain ⟨ev, hev, rfl⟩ := ent_of_rec I hv
      have := (bfs_rec I hf hev hx (hvb.1.trans hxb.1.symm)).2
      omega
    rcases hQ : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
    · rw [hQ] at hx
      simp at hx
    -- the head is not deeper than the pending delivery
    have hwl : w.1 = x.2.1 → w.2.length ≤ x.2.2.length := by
      intro h
      rw [hQ, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact (bfs_head I hf hQ hx h).2
    -- a delivery to relative depth `H` is not the head
    have hrest : ∀ v ∈ P.2, Below q v.2.1 → v.2.1.2.length + 1 = q.2.1.2.length + H →
        ∀ s, keptO v.2.2 s = true → ∃ z ∈ rest, z.2 = childName v s := by
      intro v hv hvb hvl s hs
      obtain ⟨z, hz, ez⟩ := S.slots q hm (hB hm) v hv hvb hvl s hs
      rw [hQ, List.mem_cons] at hz
      rcases hz with rfl | hz
      swap
      · exact ⟨z, hz, ez⟩
      exfalso
      change w = childName v s at ez
      have h1 : w.1 = x.2.1 := by
        rw [ez]
        exact hvb.1.trans hxb.1.symm
      have h2 := hwl h1
      have h3 : w.2.length = v.2.1.2.length + 1 := by
        rw [ez]
        simp [childName]
      omega
    by_cases ha : P.1.accepts H y w
    · obtain ⟨e1, e2, _, _⟩ := step_accept g H P hQ hf ha
      constructor
      · intro v hv hvb
        rw [e1, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hrec v hv hvb
        · have h2 := hwl (hvb.1.trans hxb.1.symm)
          change w.2.length < _
          omega
      · intro v hv hvb hvl s hs
        rw [e2]
        rw [e1, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · obtain ⟨z, hz, ez⟩ := hrest v hv hvb hvl s hs
          exact ⟨z, List.mem_append_left _ hz, ez⟩
        · obtain ⟨z, hz, ez⟩ := new_of_kept y w _ s hs
          exact ⟨z, List.mem_append_right _ hz, ez⟩
    · obtain ⟨e1, e2, _, _⟩ := step_reject g H P hQ hf ha
      constructor
      · intro v hv hvb
        rw [e1] at hv
        exact hrec v hv hvb
      · intro v hv hvb hvl s hs
        rw [e1] at hv
        rw [e2]
        exact hrest v hv hvb hvl s hs
  · -- the record is new
    rcases hQ : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
    · exfalso
      refine hm ?_
      have e : (dstep g H P).2 = P.2 := by
        by_cases hf : P.1.forest = true
        · simp [dstep, hQ, hf]
        by_cases hbd : P.1.bdry = [] <;> simp [dstep, hQ, hf, hbd]
      rwa [e] at hq'
    have hf : P.1.forest = true := by
      by_contra hf
      have e : (dstep g H P).2 = P.2 := by simp [dstep, hQ, hf]
      exact hm (e ▸ hq')
    by_cases ha : P.1.accepts H y w
    swap
    · rw [(step_reject g H P hQ hf ha).1] at hq'
      exact absurd hq' hm
    obtain ⟨e1, e2, _, _⟩ := step_accept g H P hQ hf ha
    rw [e1, List.mem_append, List.mem_singleton] at hq'
    rcases hq' with hq' | rfl
    · exact absurd hq' hm
    -- no record lies below the new one
    have hnone : ∀ v ∈ P.2, ¬ Below (d := d) (n := n) (y, w, dout g P.1 y) v.2.1 := by
      intro v hv hvb
      obtain ⟨u, hu, eu⟩ := closure S.par hv hvb.2
      rw [e1, List.map_append, List.nodup_append] at hN'
      refine hN'.2.2 w (List.mem_map.2 ⟨u, hu, ?_⟩) w (by simp) rfl
      rw [eu, hvb.1]
    constructor
    · intro v hv hvb
      rw [e1, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact absurd hvb (hnone v hv)
      · change w.2.length < w.2.length + H
        omega
    · intro v hv hvb _ s hs
      rw [e2]
      rw [e1, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact absurd hvb (hnone v hv)
      · obtain ⟨z, hz, ez⟩ := new_of_kept y w _ s hs
        exact ⟨z, List.mem_append_right _ hz, ez⟩

lemma slots_step (g : ℕ → Drw d) (H : ℕ) (hH : 1 ≤ H) (P : Exp d n × List (Rec d n))
    (S : St H P) (hN' : ((dstep g H P).2.map fun q => q.2.1).Nodup) :
    ∀ q ∈ (dstep g H P).2, ¬ Complete H (dstep g H P) q → Slots H (dstep g H P) q :=
  fun q hq hnc => (shape_step g H hH P S hN' q hq fun hm hc =>
    hnc (complete_step g H P S hN' q hm hc)).2

/-! ## The sum of the potentials -/

lemma heapR_mem {l : List (Rec d n)} {q : Rec d n} :
    ∀ k v, heapR l q k = some v → v.1 = q ∨ v.1 ∈ l := by
  intro k v hv
  rcases k with _ | k
  · rw [heapR] at hv
    obtain rfl := (Option.some.inj hv).symm
    exact Or.inl rfl
  rw [heapR] at hv
  obtain ⟨u, _, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hv
  exact Or.inr (childR_some hc).2.1

lemma mem_range_of_gen (H k : ℕ) (h : gen k = H) : k ∈ List.range' (2 ^ H - 1) (2 ^ H) := by
  have h1 := (VStep.gen_lt_iff k (H + 1)).2 (by omega)
  have h2 : ¬ k < 2 ^ H - 1 := fun hh => by
    have := (VStep.gen_lt_iff k H).1 hh
    omega
  have h3 : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ, mul_comm]
  have h4 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  rw [List.mem_range'_1]
  omega

/-- A record which becomes complete has the potential zero. -/
lemma pot_new (hZ : PotZeroStmt) {H : ℕ} (hH : 1 ≤ H) (hd : 2 ^ (H + 1) ≤ d) {lam r p : ℝ}
    (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (V : State H → ℝ) (P : Exp d n × List (Rec d n)) (q : Rec d n) (hq : q ∈ P.2)
    (hs : IsState (stateR H P.2 q)) (h1 : Shallow H P q) (h2 : Slots H P q) :
    pot lam r p H V P q = 0 := by
  have hmem : ∀ k v, heapR P.2 q k = some v → v.1 ∈ P.2 ∧ Below q v.1.2.1 ∧
      v.1.2.1.2.length = q.2.1.2.length + gen k := by
    intro k v hv
    obtain ⟨a, b, c⟩ := heapR_name P.2 q k v hv
    refine ⟨?_, ⟨a, b⟩, c⟩
    rcases heapR_mem k v hv with h | h
    · rw [h]; exact hq
    · exact h
  refine hZ d n H hH hd lam r p hlam hr hp V P q hs ?_ ?_
  · intro k hk1 hk2
    have hg : gen k = H :=
      gen_of_mem H k (by
        have h3 : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ, mul_comm]
        have h4 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
        rw [List.mem_range'_1]
        omega)
    rcases hv : heapR P.2 q k with _ | v
    · rfl
    obtain ⟨a, b, c⟩ := hmem k v hv
    have := h1 _ a b
    omega
  · intro k hk1 hk2 hk
    have hr' : k ∈ List.range' (2 ^ H - 1) (2 ^ H) := by
      have h3 : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ, mul_comm]
      have h4 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
      rw [List.mem_range'_1]
      omega
    have hg : gen k = H := gen_of_mem H k hr'
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h0 : gen 0 = 0 := by simp [gen]
      omega
    obtain ⟨v, hv, hkept⟩ := (Option.any_eq_true _ _).1 hk
    obtain ⟨a, b, c⟩ := hmem _ v hv
    have hg' := Init.gen_parent hk0
    obtain ⟨x, hx, ex⟩ := h2 v.1 a b (by omega) _ hkept
    unfold pend
    rw [List.mem_filter]
    refine ⟨hr', decide_eq_true ⟨x, hx, ?_⟩⟩
    unfold nameAt
    rw [hv, Option.bind_some, ite_eq_left hkept, ex]
    rfl

open scoped Classical in
/-- The sum of the potentials of the complete records. -/
noncomputable def Ssum (lam r p : ℝ) (H : ℕ) (V : State H → ℝ) (P : Exp d n × List (Rec d n)) :
    ℝ :=
  (P.2.map fun q => if Complete H P q then pot lam r p H V P q else 0).sum

open scoped Classical in
/-- One move changes the sum only by the changes of the potentials of the records which were
complete. -/
lemma Ssum_step (hZ : PotZeroStmt) {H : ℕ} (hH : 1 ≤ H) (hd : 2 ^ (H + 1) ≤ d) {lam r p : ℝ}
    (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (V : State H → ℝ) (g : ℕ → Drw d) (P : Exp d n × List (Rec d n)) (S : St H P)
    (S' : St H (dstep g H P)) :
    Ssum lam r p H V (dstep g H P) - Ssum lam r p H V P
      = (P.2.map fun q => if Complete H P q then
          pot lam r p H V (dstep g H P) q - pot lam r p H V P q else 0).sum := by
  classical
  have h1 : Ssum lam r p H V (dstep g H P)
      = (P.2.map fun q => if Complete H P q then pot lam r p H V (dstep g H P) q else 0).sum := by
    have hold : ∀ q ∈ P.2, q ∈ (dstep g H P).2 →
        (if Complete H (dstep g H P) q then pot lam r p H V (dstep g H P) q else 0)
          = if Complete H P q then pot lam r p H V (dstep g H P) q else 0 := by
      intro q hq hq'
      by_cases hc : Complete H P q
      · rw [ite_eq_left hc, ite_eq_left (complete_step g H P S S'.nodup q hq hc)]
      rw [ite_eq_right hc]
      split_ifs with hc'
      swap
      · rfl
      obtain ⟨a, b⟩ := shape_step g H hH P S S'.nodup q hq' fun _ => hc
      exact pot_new hZ hH hd hlam hr hp V _ q hq' (S'.isState q hq') a b
    have hcases : (dstep g H P).2 = P.2 ∨ ∃ c, (dstep g H P).2 = P.2 ++ [c] := by
      rcases hQ : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
      · left
        by_cases hf : P.1.forest = true
        · simp [dstep, hQ, hf]
        by_cases hbd : P.1.bdry = [] <;> simp [dstep, hQ, hf, hbd]
      by_cases hf : P.1.forest = true
      swap
      · left
        simp [dstep, hQ, hf]
      by_cases ha : P.1.accepts H y w
      · exact Or.inr ⟨_, (step_accept g H P hQ hf ha).1⟩
      · exact Or.inl (step_reject g H P hQ hf ha).1
    unfold Ssum
    rcases hcases with e | ⟨c, e⟩
    · refine congrArg List.sum ?_
      conv_lhs => arg 2; rw [e]
      exact List.map_congr_left fun q hq => hold q hq (by rw [e]; exact hq)
    · have hc0 : (if Complete H (dstep g H P) c then pot lam r p H V (dstep g H P) c else 0)
          = 0 := by
        split_ifs with hc'
        swap
        · rfl
        have hcm : c ∈ (dstep g H P).2 := by
          rw [e]
          exact List.mem_append_right _ (List.mem_singleton_self c)
        have hcn : c ∉ P.2 := by
          intro h
          have hN := S'.nodup
          rw [e, List.map_append, List.nodup_append] at hN
          exact hN.2.2 c.2.1 (List.mem_map.2 ⟨c, h, rfl⟩) c.2.1 (by simp) rfl
        obtain ⟨a, b⟩ := shape_step g H hH P S S'.nodup c hcm fun h => absurd h hcn
        exact pot_new hZ hH hd hlam hr hp V _ c hcm (S'.isState c hcm) a b
      conv_lhs => arg 1; arg 2; rw [e]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hc0, add_zero]
      exact congrArg List.sum (List.map_congr_left fun q hq =>
        hold q hq (by rw [e]; exact List.mem_append_left _ hq))
  rw [h1]
  unfold Ssum
  induction P.2 with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    split_ifs <;> ring

end ChildRun

end ArwHighDim.Seeded.Lower.LowerCut
