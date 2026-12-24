/-
The deferred jumps, second clause: without one there is at most one tree, and the addresses of its
vertices have the distances of the numbers.
-/
import LongRange.Forest.DomShapeFirst
import LongRange.Forest.CoinTools
import LongRange.Forest.VDist

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## Addresses of a tree -/

/-- The numbers below `N` which are there have addresses as the vertices of a binary tree. -/
structure Shaped (T : ℕ → TCell G) (N : ℕ) (V : ℕ → List (Fin 2)) : Prop where
  root : V 1 = []
  child : ∀ i < N, 2 ≤ i → Present T i → ∃ c, V i = V (i / 2) ++ [c]
  inj : ∀ i < N, ∀ j < N, Present T i → Present T j → V i = V j → i = j

lemma le_lcp_iff (v w : List (Fin 2)) (k : ℕ) :
    k ≤ lcp v w ↔ k ≤ v.length ∧ k ≤ w.length ∧ v.take k = w.take k := by
  induction v generalizing w k with
  | nil => cases w <;> cases k <;> simp [lcp]
  | cons a v ih =>
    cases w with
    | nil => cases k <;> simp [lcp]
    | cons b w =>
      cases k with
      | zero => simp
      | succ k => by_cases h : a = b <;> simp [lcp, h, ih]

lemma Shaped.up {T : ℕ → TCell G} {N V} (h : Shaped T N V) (i : ℕ) (hi : i < N)
    (hp : Present T i) : (V i).length = Nat.log2 i ∧
      ∀ k ≤ Nat.log2 i, Present T (anc i k) ∧ anc i k < N ∧ V (anc i k) = (V i).take k := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h10 : Nat.log2 1 = 0 := by decide
    rcases eq_or_lt_of_le hp.1 with h1 | h2
    · subst h1
      refine ⟨by simp [h.root, h10], fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      rw [anc_zero le_rfl]
      exact ⟨hp, hi, by simp [h.root]⟩
    have hj := (Coin.present_half h2 hp).1
    have hlt : i / 2 < i := Nat.div_lt_self (by omega) one_lt_two
    have hl : Nat.log2 i = Nat.log2 (i / 2) + 1 := by
      have h1 := log2_div_pow i 1
      rw [pow_one] at h1
      have : 1 ≤ Nat.log2 i := (Nat.le_log2 (by omega)).2 (by rw [pow_one]; omega)
      omega
    obtain ⟨c, hc⟩ := h.child i hi h2 hp
    obtain ⟨a1, a2⟩ := ih _ hlt (hlt.trans hi) hj
    have hlen : (V i).length = Nat.log2 i := by rw [hc, List.length_append, a1, hl]; rfl
    refine ⟨hlen, fun k hk => ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hk
    · rw [anc_of_le le_rfl, List.take_of_length_le hlen.le]
      exact ⟨hp, hi, rfl⟩
    have e : anc i k = anc (i / 2) k := by
      unfold anc
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      congr 2
      omega
    rw [e, hc, List.take_append_of_le_length (by omega)]
    exact a2 k (by omega)

lemma Shaped.dist {T : ℕ → TCell G} {N V} (h : Shaped T N V) {i j : ℕ} (hi : i < N) (hj : j < N)
    (pi : Present T i) (pj : Present T j) : wdist (V i) (V j) = vdist i j := by
  obtain ⟨li, ui⟩ := h.up i hi pi
  obtain ⟨lj, uj⟩ := h.up j hj pj
  have : lcp (V i) (V j) = meet i j := by
    refine eq_of_forall_le_iff fun k => ?_
    rw [le_lcp_iff, le_meet_iff pi.1 pj.1, li, lj]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    obtain ⟨p1, n1, e1⟩ := ui k h1
    obtain ⟨p2, n2, e2⟩ := uj k h2
    rw [← e1, ← e2]
    exact ⟨h.inj _ n1 _ n2 p1 p2, congrArg V⟩
  unfold wdist vdist
  rw [this, li, lj]

/-! ## Before the first deferred jump -/

/-- The addresses of the vertices and of the targets not delivered, for one tree. -/
structure TreeShape (e : Epoch G) (l : Lab G) : Prop where
  shaped : Shaped e.tree e.next l.vert
  arr : ∀ i < e.next, Present e.tree i → l.vert i ∈ l.arrivals
  todo : ∀ p < e.next, ∀ u ∈ l.todo p, (∃ c, u = l.vert p ++ [c]) ∧
    ∀ j < e.next, Present e.tree j → l.vert j ≠ u
  seen : e.seen = ∅

/-- The state before any jump is deferred. -/
structure Shape (σ : PState G) (l : Lab G) : Prop where
  queue : σ.queue = []
  waiting : σ.waiting = [] ∨ (allTrees σ = [] ∧ l.waiting = [[]] ∧ σ.used = ∅)
  one : (allTrees σ).length ≤ 1
  tree : ∀ e ∈ allTrees σ, TreeShape e l

def NoBlock (σ : PState G) : Prop := ∀ e ∈ allTrees σ, e.blocked = []

lemma noBlock_of_step {H : ℕ} {s : MStacks G} {σ : PState G} (h : NoBlock (step H s σ)) :
    NoBlock σ := by
  revert h
  unfold NoBlock allTrees step treeStep queueStep rootStep visitSite
  cases hc : σ.cur <;> dsimp only <;> repeat' split
  all_goals intro h e he; simp_all [or_imp, forall_and] <;> rcases he with he | rfl <;> simp_all

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- A state with one tree and nothing deferred. -/
lemma shape_one {τ : PState G} {l : Lab G} {e : Epoch G} (hq : τ.queue = []) (hw : τ.waiting = [])
    (hd : τ.done = []) (hc : τ.cur = some e) (h : TreeShape e l) (hb : e.blocked = []) :
    NoBlock τ ∧ Shape τ l := by
  have ht : allTrees τ = [e] := by simp [allTrees, hd, hc]
  exact ⟨by simpa [NoBlock, ht], hq, Or.inl hw, by simp [ht], by simpa [ht]⟩

lemma shape_free {H : ℕ} {s : MStacks G} {σ : PState G} {l : Lab G} (hc : σ.cur = none)
    (hwl : l.waiting.length = σ.waiting.length) (hsub : ∀ w ∈ words σ l, w ∈ l.arrivals)
    (hb : NoBlock σ) (h : Shape σ l) :
    NoBlock (step H s σ) ∧ Shape (step H s σ) (labStep H s σ l) := by
  cases hw : σ.waiting with
  | nil =>
    have h1 : step H s σ = σ := by simp only [step, hc, h.queue, hw]
    have h2 : labStep H s σ l = l := by simp only [labStep, hc, h.queue, hw]
    rw [h1, h2]
    exact ⟨hb, h⟩
  | cons x rest =>
    obtain ⟨hall, hlw, hU⟩ := h.waiting.resolve_left (by simp [hw])
    have hd : σ.done = [] := by simpa [allTrees, hc] using hall
    have hx : x ∉ σ.used := by simp [hU]
    have hrest : rest = [] := by
      rw [hlw, hw] at hwl
      exact List.length_eq_zero_iff.1 (by simpa using hwl.symm)
    have h0 : [] ∈ l.arrivals := hsub [] (by simp [words, hlw])
    have h1 : step H s σ = rootStep s σ x rest := by
      simp only [step, hc, h.queue, hw, hx, ite_false]
    set K := kidWords (visitAt s x (σ.log.count x) (σ.bit x)).2.2 [] with hK
    have h2 : labStep H s σ l = { l with
        waiting := []
        vert := fun _ => []
        todo := Function.update (fun _ => []) 1 K
        arrivals := l.arrivals ∪ K.toFinset
        reads := l.reads ++ readsOf s x (σ.log.count x)
          (visitAt s x (σ.log.count x) (σ.bit x)).1 [] } := by
      have hv : Function.update (fun _ : ℕ => ([] : List (Fin 2))) 1 [] = fun _ => [] :=
        Function.update_eq_self 1 (fun _ : ℕ => ([] : List (Fin 2)))
      simp only [labStep, hc, h.queue, hw, hx, ite_false, hlw, List.headD_cons, List.tail_cons,
        ← hK, hv]
    rw [h1, h2]
    refine shape_one h.queue hrest hd rfl ?_ rfl
    have one : ∀ i < 2, 1 ≤ i → i = 1 := fun i _ _ => by omega
    refine ⟨⟨rfl, fun i (hi : i < 2) h2i _ => by omega,
      fun i (hi : i < 2) j (hj : j < 2) pi pj _ => by rw [one i hi pi.1, one j hj pj.1]⟩,
      fun i _ _ => Finset.mem_union_left _ h0, fun p (hp : p < 2) u hu => ?_, by simp [hU]⟩
    change u ∈ Function.update (fun _ => []) 1 K p at hu
    rcases eq_or_ne p 1 with rfl | hp1
    · rw [Function.update_self] at hu
      obtain ⟨hne, hdl⟩ := mem_kidList ((kidWords_sublist _ _).subset hu)
      refine ⟨⟨u.getLast hne, ?_⟩, fun j _ _ => hne.symm⟩
      conv_lhs => rw [← List.dropLast_append_getLast hne, hdl]
    · rw [Function.update_of_ne hp1] at hu
      exact absurd hu List.not_mem_nil

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- A number which is not there. -/
lemma TreeShape.skip {e : Epoch G} {l : Lab G} (h : TreeShape e l) (hn : ¬ Present e.tree e.next)
    (h0 : l.todo e.next = []) : TreeShape {e with next := e.next + 1} l := by
  have key : ∀ i < e.next + 1, Present e.tree i → i < e.next := fun i hi hp =>
    lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun he => hn (he ▸ hp))
  refine ⟨⟨h.shaped.root, fun i hi h2 hp => h.shaped.child i (key i hi hp) h2 hp,
    fun i hi j hj pi pj => h.shaped.inj i (key i hi pi) j (key j hj pj) pi pj⟩,
    fun i hi hp => h.arr i (key i hi hp) hp, fun p hp u hu => ?_, h.seen⟩
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ (show p < e.next + 1 from hp)) with rfl | hp
  · rw [h0] at hu
    exact absurd hu List.not_mem_nil
  · exact ⟨(h.todo p hp u hu).1, fun j hj pj => (h.todo p hp u hu).2 j (key j hj pj) pj⟩

omit [Fintype G] in
/-- A new vertex gets the address of the arrival which it takes. -/
lemma TreeShape.grow {e : Epoch G} {l : Lab G} (h : TreeShape e l) (h2 : 2 ≤ e.next)
    {w : List (Fin 2)} {t K : List (List (Fin 2))}
    (hwt : l.todo (e.next / 2) = w :: t) (hwA : w ∈ l.arrivals)
    (hnd : ((List.range e.next).flatMap l.todo).Nodup) (hK : Disjoint l.arrivals K.toFinset)
    (hform : ∀ u ∈ K, ∃ c, u = w ++ [c]) (c : TCell G) (td : ℕ → List G)
    (R : List (List (Fin 2) × G × ℕ)) :
    TreeShape {e with tree := Function.update e.tree e.next c, todo := td, next := e.next + 1}
      { l with
        vert := Function.update l.vert e.next w
        todo := Function.update (Function.update l.todo (e.next / 2) t) e.next K
        arrivals := l.arrivals ∪ K.toFinset
        reads := R } := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have hpar : e.next / 2 < e.next := Nat.div_lt_self (by omega) one_lt_two
  have pres : ∀ j < e.next + 1, Present (Function.update e.tree e.next c) j → Present e.tree j :=
    fun j hj => (TreeVisits.present_update e.tree c (by omega)).1
  have old : ∀ j, j < e.next → Function.update l.vert e.next w j = l.vert j := fun j hj =>
    Function.update_of_ne (by omega) _ _
  have new : Function.update l.vert e.next w e.next = w := Function.update_self _ _ _
  have lt : ∀ {i}, i < e.next + 1 → i = e.next ∨ i < e.next := fun hi =>
    eq_or_lt_of_le (Nat.le_of_lt_succ hi)
  have hw := h.todo _ hpar w (hwt ▸ List.mem_cons_self)
  have harr : ∀ j < e.next + 1, Present e.tree j →
      Function.update l.vert e.next w j ∈ l.arrivals := by
    intro j hj pj
    rcases lt hj with rfl | hj
    · rwa [new]
    · rw [old j hj]
      exact h.arr j hj pj
  refine ⟨⟨?_, fun i (hi : i < e.next + 1) h2i pi => ?_,
    fun i (hi : i < e.next + 1) j (hj : j < e.next + 1) pi pj hij => ?_⟩,
    fun i hi pi => Finset.mem_union_left _ (harr i hi (pres i hi pi)),
    fun p (hp' : p < e.next + 1) u hu => ?_, h.seen⟩
  · change Function.update l.vert e.next w 1 = []
    rw [old 1 h2]
    exact h.shaped.root
  · change ∃ d, Function.update l.vert e.next w i
      = Function.update l.vert e.next w (i / 2) ++ [d]
    rcases lt hi with rfl | hi'
    · rw [new, old _ hpar]
      exact hw.1
    · rw [old i hi', old _ (by omega)]
      exact h.shaped.child i hi' h2i (pres i hi pi)
  · change Function.update l.vert e.next w i = Function.update l.vert e.next w j at hij
    rcases lt hi with hi' | hi' <;> rcases lt hj with hj' | hj'
    · rw [hi', hj']
    · rw [hi', new, old j hj'] at hij
      exact absurd hij.symm (hw.2 j hj' (pres j hj pj))
    · rw [hj', new, old i hi'] at hij
      exact absurd hij (hw.2 i hi' (pres i hi pi))
    · rw [old i hi', old j hj'] at hij
      exact h.shaped.inj i hi' j hj' (pres i hi pi) (pres j hj pj) hij
  · change u ∈ Function.update (Function.update l.todo (e.next / 2) t) e.next K p at hu
    change (∃ d, u = Function.update l.vert e.next w p ++ [d]) ∧
      ∀ j < e.next + 1, Present (Function.update e.tree e.next c) j →
        Function.update l.vert e.next w j ≠ u
    rcases lt hp' with rfl | hp'
    · rw [Function.update_self] at hu
      rw [new]
      refine ⟨hform u hu, fun j hj pj he => ?_⟩
      exact Finset.disjoint_left.1 hK (harr j hj (pres j hj pj))
        (he ▸ List.mem_toFinset.2 hu)
    rw [Function.update_of_ne (by omega : p ≠ e.next)] at hu
    have hu' : u ∈ l.todo p := by
      rcases eq_or_ne p (e.next / 2) with rfl | hne
      · rw [Function.update_self] at hu
        rw [hwt]
        exact List.mem_cons_of_mem _ hu
      · rwa [Function.update_of_ne hne] at hu
    rw [old p hp']
    refine ⟨(h.todo p hp' u hu').1, fun j hj pj => ?_⟩
    rcases lt hj with rfl | hj'
    · rw [new]
      rintro rfl
      have := (flatMap_range_head l.todo hpar hwt).nodup_iff.1 hnd
      exact (List.nodup_cons.1 this).1 (List.mem_flatMap.2 ⟨p, List.mem_range.2 hp', hu⟩)
    · rw [old j hj']
      exact (h.todo p hp' u hu').2 j hj' (pres j hj pj)

/-- The step defers a jump of the tree `e`. -/
def Deferred (H : ℕ) (s : MStacks G) (σ : PState G) (l : Lab G) (e : Epoch G) : Prop :=
  Present e.tree e.next ∧ ∃ (z : G) (rest : List G) (w : List (Fin 2)) (t : List (List (Fin 2))),
    e.todo (e.next / 2) = z :: rest ∧ l.todo (e.next / 2) = w :: t ∧
    Blocked H e.seen e.tree e.next (z - e.root) ∧
    (labStep H s σ l).arrivals = l.arrivals ∧ (labStep H s σ l).reads = l.reads

lemma shape_tree {H : ℕ} {s : MStacks G} {σ : PState G} {l : Lab G} {e : Epoch G}
    (hc : σ.cur = some e) (h2 : 2 ≤ e.next) (hT : TodoOK σ)
    (hlen : ∀ i, (l.todo i).length = (e.todo i).length) (hnw : (words σ l).Nodup)
    (hsub : ∀ w ∈ words σ l, w ∈ l.arrivals)
    (harr : ∀ u ∈ l.arrivals, u = [] ∨ u ∈ l.reads.map Prod.fst)
    (hnd : ((labStep H s σ l).reads.map Prod.fst).Nodup)
    (hb : NoBlock σ) (h : Shape σ l) :
    (NoBlock (step H s σ) ∧ Shape (step H s σ) (labStep H s σ l)) ∨
      (¬ NoBlock (step H s σ) ∧ Deferred H s σ l e) := by
  have hstep : step H s σ = treeStep H s σ e := by simp only [step, hc]
  have hd : σ.done = [] := by
    have := h.one
    simpa [allTrees, hc] using this
  have he : e ∈ allTrees σ := by simp [allTrees, hc]
  have hE := h.tree e he
  have heb := hb e he
  have hW : σ.waiting = [] := h.waiting.resolve_right fun hh => by
    rw [hh.1] at he
    exact List.not_mem_nil he
  rw [hstep]
  unfold treeStep
  by_cases hnb : numBound H (Fintype.card G) ≤ e.next
  · have hlab : labStep H s σ l = l := by simp only [labStep, hc, hnb, true_or, ite_true]
    rw [ite_eq_left hnb, hlab]
    have : allTrees {σ with cur := none, done := σ.done ++ [e]} = allTrees σ := by
      simp [allTrees, hc]
    refine Or.inl ⟨fun f hf => hb f (this ▸ hf), h.queue, Or.inl hW, this ▸ h.one,
      fun f hf => h.tree f (this ▸ hf)⟩
  rw [ite_eq_right hnb]
  by_cases hp : Present e.tree e.next
  swap
  · have hlab : labStep H s σ l = l := by
      simp only [labStep, hc, hp, not_false_eq_true, or_true, ite_true]
    rw [ite_eq_left hp, hlab]
    have h0 : l.todo e.next = [] := by
      have := hlen e.next
      rw [(hT.1 e hc).1 _ le_rfl] at this
      exact List.length_eq_zero_iff.1 this
    exact Or.inl (shape_one h.queue hW hd rfl (hE.skip hp h0) heb)
  rw [ite_eq_right (not_not.2 hp)]
  have hpar : e.next / 2 < e.next := Nat.div_lt_self (by omega) one_lt_two
  cases hz : e.todo (e.next / 2) with
  | nil =>
    exfalso
    have hh := (Coin.present_half h2 hp)
    have h1 := ((hT.1 e hc).2 _ hpar).1 hh.1
    have h3 : (({2 * (e.next / 2), 2 * (e.next / 2) + 1} : Finset ℕ).filter
        fun c => c < e.next ∧ Present e.tree c)
          ⊆ Finset.Ico (2 * (e.next / 2)) e.next := by
      intro c hc'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hc'
      rw [Finset.mem_Ico]
      omega
    have h4 := Finset.card_le_card h3
    rw [Nat.card_Ico] at h4
    rw [hz, List.length_nil] at h1
    omega
  | cons z rest =>
    obtain ⟨w, t, hwt⟩ : ∃ w t, l.todo (e.next / 2) = w :: t := by
      have := hlen (e.next / 2)
      rw [hz] at this
      cases hl : l.todo (e.next / 2) with
      | nil => rw [hl] at this; simp at this
      | cons w t => exact ⟨w, t, rfl⟩
    have hsubl : ((List.range e.next).flatMap l.todo).Sublist (words σ l) := by
      simp only [words, curWords, hc, Option.elim_some]
      exact List.sublist_append_right _ _
    have hwm : w ∈ (List.range e.next).flatMap l.todo :=
      List.mem_flatMap.2 ⟨_, List.mem_range.2 hpar, hwt ▸ List.mem_cons_self⟩
    have hwA : w ∈ l.arrivals := hsub w (hsubl.subset hwm)
    dsimp only
    by_cases hbl : Blocked H e.seen e.tree e.next (z - e.root)
    · have hlab : labStep H s σ l = { l with
          todo := Function.update l.todo (e.next / 2) t, queue := l.queue ++ [w] } := by
        simp only [labStep, hc, hnb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, ite_true,
          hwt, List.headD_cons, List.tail_cons]
      rw [ite_eq_left hbl, hlab]
      refine Or.inr ⟨fun hN => ?_, ?_⟩
      · have := hN _ (List.mem_append_right _ (List.mem_singleton_self _))
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) this
      exact ⟨hp, z, rest, w, t, hz, hwt, hbl, by rw [hlab], by rw [hlab]⟩
    · set v := visitAt s z (σ.log.count z) (σ.bit z) with hv
      set K := kidWords v.2.2 w with hK
      have hlab : labStep H s σ l = { l with
          vert := Function.update l.vert e.next w
          todo := Function.update (Function.update l.todo (e.next / 2) t) e.next K
          arrivals := l.arrivals ∪ K.toFinset
          reads := l.reads ++ readsOf s z (σ.log.count z) v.1 w } := by
        simp only [labStep, hc, hnb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, hwt,
          List.headD_cons, List.tail_cons, ← hv, ← hK]
      rw [hlab] at hnd
      have hcard := card_arrivals_visit s z (σ.log.count z) (σ.bit z) w harr hnd
      rw [← hv, ← hK] at hcard
      have hdis : Disjoint l.arrivals K.toFinset := Finset.card_union_eq_card_add_card.1
        (le_antisymm (Finset.card_union_le _ _)
          (hcard ▸ Nat.add_le_add_left (List.toFinset_card_le _) _))
      have hform : ∀ u ∈ K, ∃ d, u = w ++ [d] := fun u hu => by
        obtain ⟨hne, hdl⟩ := mem_kidList ((kidWords_sublist _ _).subset hu)
        refine ⟨u.getLast hne, ?_⟩
        conv_lhs => rw [← List.dropLast_append_getLast hne, hdl]
      rw [ite_eq_right hbl, hlab]
      exact Or.inl (shape_one h.queue hW hd rfl
        (hE.grow h2 hwt hwA (hnw.sublist hsubl) hdis hform _ _ _) heb)

/-- **Before the first deferred jump** the addresses are those of one tree. -/
theorem domShape_before (dom : DomReadsBound) (todo : LinkTodoBound) (link : LinkGoodPiece)
    (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (n : ℕ) (hH : 1 ≤ H) (hN : NoBlock (labRun H s a n).1) :
    Shape (labRun H s a n).1 (labRun H s a n).2 := by
  induction n with
  | zero =>
    have h0 : allTrees (start a (Pi.single (0 : G) 1)) = [] := rfl
    exact ⟨rfl, Or.inr ⟨h0, rfl, rfl⟩, by simp [labRun, h0],
      fun e he => absurd (h0 ▸ he) List.not_mem_nil⟩
  | succ n ih =>
    have hd := dom G H s a n hH
    have hd' := dom G H s a (n + 1) hH
    dsimp only at hd hd'
    obtain ⟨hσ, -, hwl, hlen, hnw, hsub, -, -, -, harr⟩ := hd
    have hnd := hd'.2.2.2.2.2.2.1
    rw [labRun_succ] at hnd hN ⊢
    have hb := noBlock_of_step hN
    have h := ih hb
    cases hc : (labRun H s a n).1.cur with
    | none => exact (shape_free hc hwl hsub hb h).2
    | some e =>
      have hG := link G H s a (Pi.single 0 1) n
      have hT := todo G H s a (Pi.single 0 1) n hH
      unfold stateSeq at hσ
      rw [← hσ] at hG hT
      have he : e ∈ allTrees (labRun H s a n).1 := by simp [allTrees, hc]
      rcases shape_tree hc (hG.2.2.1 e he).1 hT (hlen e hc) hnw hsub harr hnd hb h with h1 | h1
      · exact h1.2
      · exact absurd hN h1.1

/-- The second clause of `DomShapeBound`. -/
theorem domShape_dist (dom : DomReadsBound) (todo : LinkTodoBound) (link : LinkGoodPiece)
    (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (n : ℕ) (hH : 1 ≤ H)
    (hN : ∀ e ∈ allTrees (labRun H s a n).1, e.blocked = []) :
    (allTrees (labRun H s a n).1).length ≤ 1 ∧
      ∀ e ∈ allTrees (labRun H s a n).1, ∀ i < e.next, ∀ j < e.next, Present e.tree i →
        Present e.tree j →
        wdist ((labRun H s a n).2.vert i) ((labRun H s a n).2.vert j) = vdist i j :=
  have h := domShape_before dom todo link G H s a n hH hN
  ⟨h.one, fun e he _ hi _ hj pi pj => (h.tree e he).shaped.dist hi hj pi pj⟩

end Forest
end ArwLongrange
