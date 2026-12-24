/-
The sum of the steps of an address is the site of its arrival, for marks which agree with the jumps
read.
-/
import LongRange.Forest.DomReadsPiece
import LongRange.Forest.State
import LongRange.Forest.GoodFactsPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## One visit -/

/-- The marks agree with the jumps in a list of reads. -/
def Agrees (s : MStacks G) (R : List (List (Fin 2) × G × ℕ)) (m : PropMarks G) : Prop :=
  ∀ q ∈ R, ∀ t : Option G, s q.2.1 q.2.2 = some t →
    (m q.1).1 = t.isSome ∧ ∀ z ∈ t, (m q.1).2 = z - q.2.1

omit [DecidableEq G] [Fintype G] in
lemma ppos_concat (m : PropMarks G) (w : List (Fin 2)) (j : Fin 2) :
    ppos m (w ++ [j]) = ppos m w + (m (w ++ [j])).2 := by
  unfold ppos
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ,
    List.take_of_length_le (l := w ++ [j]) (by simp)]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k hk => ?_)
  rw [List.take_append_of_le_length (Finset.mem_range.1 hk)]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma ppresent_concat {m : PropMarks G} {w : List (Fin 2)} {j : Fin 2} (hw : PPresent m w)
    (hj : (m (w ++ [j])).1 = true) : PPresent m (w ++ [j]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
  · rw [List.take_append_of_le_length (show k + 1 ≤ w.length from h)]
    exact hw k h
  · rwa [List.take_of_length_le (by simp)]

omit [Fintype G] [DecidableEq G] in
/-- **One visit**: the retained targets are the sites of the addresses made for them. -/
lemma visit_pos (s : MStacks G) (y : G) (i : ℕ) (b : Bool) (w : List (Fin 2)) (m : PropMarks G)
    (hm : Agrees s (readsOf s y i (visitAt s y i b).1 w) m) (hw : PPresent m w)
    (hpos : ppos m w = y) :
    (kidWords (visitAt s y i b).2.2 w).map (ppos m) = (visitAt s y i b).2.2.filterMap id ∧
      ∀ u ∈ kidWords (visitAt s y i b).2.2 w, PPresent m u := by
  classical
  set v := visitAt s y i b with hv
  have hj : (List.range v.1).filterMap (fun k => s y (i + k)) = v.2.2 := (visitAt_jumps s y i b).1
  set F := (List.range v.1).filter fun k => (s y (i + k)).isSome with hF
  have hmap : F.map (fun k => s y (i + k)) = v.2.2.map some := by
    rw [← hj, hF]
    induction List.range v.1 with
    | nil => rfl
    | cons k t ih => cases h : s y (i + k) <;> simp [h, ih]
  have key : ∀ q ∈ v.2.2.zipIdx, ∀ z, q.1 = some z →
      ppos m (w ++ [Fin.ofNat 2 q.2]) = z ∧ PPresent m (w ++ [Fin.ofNat 2 q.2]) := by
    rintro ⟨t, j⟩ hq z rfl
    rw [List.mem_zipIdx_iff_getElem?] at hq
    have h1 := congrArg (fun l => l[j]?) hmap
    simp only [List.getElem?_map, hq, Option.map_some] at h1
    obtain ⟨k, hk, hs⟩ := Option.map_eq_some_iff.1 h1
    have hmem : (w ++ [Fin.ofNat 2 j], y, i + k) ∈ readsOf s y i v.1 w :=
      List.mem_map.2 ⟨(k, j), List.mem_zipIdx_iff_getElem?.2 hk, rfl⟩
    obtain ⟨a1, a2⟩ := hm _ hmem _ hs
    refine ⟨?_, ppresent_concat hw a1⟩
    rw [ppos_concat, hpos, a2 z rfl, add_sub_cancel]
  constructor
  · have : v.2.2.filterMap id = v.2.2.zipIdx.filterMap fun q => q.1 := by
      conv_lhs => rw [← List.zipIdx_map_fst 0 v.2.2]
      rw [List.filterMap_map]
      rfl
    rw [this]
    unfold kidWords
    rw [List.map_filterMap]
    refine List.filterMap_congr fun q hq => ?_
    cases h : q.1 with
    | none => rfl
    | some z => exact congrArg some (key q hq z h).1
  · intro u hu
    obtain ⟨q, hq, he⟩ := List.mem_filterMap.1 hu
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
    exact (key q hq z hz).2

/-! ## The invariant -/

/-- The sites of the addresses are those of the process. -/
structure PosInv (m : PropMarks G) (σ : PState G) (l : Lab G) : Prop where
  arr : ∀ w ∈ l.arrivals, PPresent m w
  queue : l.queue.map (ppos m) = σ.queue
  waiting : l.waiting.map (ppos m) = σ.waiting
  todo : ∀ e, σ.cur = some e → ∀ i, (l.todo i).map (ppos m) = e.todo i
  vert : ∀ e, σ.cur = some e → ∀ i < e.next, Present e.tree i →
    l.vert i ∈ l.arrivals ∧ ppos m (l.vert i) = e.root + posOf e.tree i
  used : ∀ x ∈ σ.used, ∃ w ∈ l.arrivals, ppos m w = x

omit [Fintype G] in
/-- A visit adds its targets as arrivals. -/
lemma PosInv.grow {m : PropMarks G} {σ : PState G} {l : Lab G} (h : PosInv m σ l) {y : G}
    {w : List (Fin 2)} (hw : w ∈ l.arrivals) (hy : ppos m w = y) {K : List (List (Fin 2))}
    (hK : ∀ u ∈ K, PPresent m u) :
    (∀ u ∈ l.arrivals ∪ K.toFinset, PPresent m u) ∧
      ∀ x ∈ insert y σ.used, ∃ u ∈ l.arrivals ∪ K.toFinset, ppos m u = x := by
  refine ⟨fun u hu => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_union.1 hu with hu | hu
    · exact h.arr u hu
    · exact hK u (List.mem_toFinset.1 hu)
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨w, Finset.mem_union_left _ hw, hy⟩
    · obtain ⟨u, hu, he⟩ := h.used x hx
      exact ⟨u, Finset.mem_union_left _ hu, he⟩

lemma pos_tree {H : ℕ} {s : MStacks G} {m : PropMarks G} {σ : PState G} {l : Lab G} {e : Epoch G}
    (hc : σ.cur = some e) (h2 : 2 ≤ e.next) (hT : TodoOK σ)
    (hW : ∀ w ∈ words σ l, w ∈ l.arrivals) (h : PosInv m σ l)
    (hm : Agrees s (labStep H s σ l).reads m) : PosInv m (step H s σ) (labStep H s σ l) := by
  have hstep : step H s σ = treeStep H s σ e := by simp only [step, hc]
  have hskip : ¬ Present e.tree e.next →
      PosInv m ({σ with cur := some {e with next := e.next + 1}}) l := by
    intro hp
    refine ⟨h.arr, h.queue, h.waiting, fun e' he' => ?_, fun e' he' i hi hpi => ?_, h.used⟩
    · obtain rfl := (Option.some.inj he').symm
      exact h.todo e hc
    · obtain rfl := (Option.some.inj he').symm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h.vert e hc i hi hpi
      · exact absurd hpi hp
  rw [hstep]
  unfold treeStep
  by_cases hb : numBound H (Fintype.card G) ≤ e.next
  · have hlab : labStep H s σ l = l := by simp only [labStep, hc, hb, true_or, ite_true]
    rw [ite_eq_left hb, hlab]
    exact ⟨h.arr, h.queue, h.waiting, fun e' he' => absurd he' (by simp),
      fun e' he' => absurd he' (by simp), h.used⟩
  rw [ite_eq_right hb]
  by_cases hp : Present e.tree e.next
  swap
  · have hlab : labStep H s σ l = l := by
      simp only [labStep, hc, hp, not_false_eq_true, or_true, ite_true]
    rw [ite_eq_left hp, hlab]
    exact hskip hp
  rw [ite_eq_right (not_not.2 hp)]
  have hpar : e.next / 2 < e.next := Nat.div_lt_self (by omega) one_lt_two
  cases hz : e.todo (e.next / 2) with
  | nil =>
    -- a number which is there has a target left
    exfalso
    obtain ⟨hpv, hk⟩ := parent_of_present h2 hp
    have hlen := ((hT.1 e hc).2 _ hpar).1 hpv
    rw [hz, List.length_nil, zero_add] at hlen
    have hfree : (({2 * (e.next / 2), 2 * (e.next / 2) + 1} : Finset ℕ).filter
        fun c => c < e.next ∧ Present e.tree c).card ≤ e.next % 2 := by
      rcases Nat.mod_two_eq_zero_or_one e.next with h0 | h1
      · rw [h0, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc' h'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
        omega
      · rw [h1, Finset.card_le_one]
        intro c hc' d hd'
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hc' hd'
        omega
    omega
  | cons z rest =>
    have htodo := h.todo e hc (e.next / 2)
    rw [hz] at htodo
    obtain ⟨w, t, hwt, hwz, htr⟩ := List.map_eq_cons_iff.1 htodo
    have hwA : w ∈ l.arrivals := by
      refine hW w ?_
      simp only [words, curWords, hc, Option.elim_some, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨_, List.mem_range.2 hpar, hwt ▸ List.mem_cons_self⟩
    have hup : ∀ i, (Function.update l.todo (e.next / 2) t i).map (ppos m)
        = Function.update e.todo (e.next / 2) rest i := by
      intro i
      rcases eq_or_ne i (e.next / 2) with rfl | hi
      · rw [Function.update_self, Function.update_self]
        exact htr
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact h.todo e hc i
    dsimp only
    by_cases hbl : Blocked H e.seen e.tree e.next (z - e.root)
    · have hlab : labStep H s σ l = { l with
          todo := Function.update l.todo (e.next / 2) t, queue := l.queue ++ [w] } := by
        simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, ite_true,
          hwt, List.headD_cons, List.tail_cons]
      rw [ite_eq_left hbl, hlab]
      refine ⟨h.arr, ?_, h.waiting, fun e' he' => ?_, fun e' he' i hi hpi => ?_, h.used⟩
      · change (l.queue ++ [w]).map (ppos m) = σ.queue ++ [z]
        rw [List.map_append, h.queue, List.map_singleton, hwz]
      · obtain rfl := (Option.some.inj he').symm
        exact hup
      · obtain rfl := (Option.some.inj he').symm
        change Present (dropKid e.tree e.next) i at hpi
        change _ ∧ _ = e.root + posOf (dropKid e.tree e.next) i
        rw [posOf_dropKid]
        exact h.vert e hc i hi ((present_dropKid h2 hp hi).1 hpi)
    · set v := visitAt s z (σ.log.count z) (σ.bit z) with hv
      set K := kidWords v.2.2 w with hK
      have hlab : labStep H s σ l = { l with
          vert := Function.update l.vert e.next w
          todo := Function.update (Function.update l.todo (e.next / 2) t) e.next K
          arrivals := l.arrivals ∪ K.toFinset
          reads := l.reads ++ readsOf s z (σ.log.count z) v.1 w } := by
        simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, hwt,
          List.headD_cons, List.tail_cons, ← hv, ← hK]
      rw [hlab] at hm
      have hvp := visit_pos s z (σ.log.count z) (σ.bit z) w m
        (fun q hq => hm q (List.mem_append_right _ hq)) (h.arr w hwA) hwz
      rw [← hv, ← hK] at hvp
      obtain ⟨g1, g2⟩ := h.grow hwA hwz hvp.2
      rw [ite_eq_right hbl, hlab]
      refine ⟨g1, h.queue, h.waiting, fun e' he' => ?_, fun e' he' i hi hpi => ?_, g2⟩
      · obtain rfl := (Option.some.inj he').symm
        intro i
        change (Function.update (Function.update l.todo (e.next / 2) t) e.next K i).map (ppos m)
          = Function.update (Function.update e.todo (e.next / 2) rest) e.next
              (v.2.2.filterMap id) i
        rcases eq_or_ne i e.next with rfl | hi
        · rw [Function.update_self, Function.update_self]
          exact hvp.1
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          exact hup i
      · obtain rfl := (Option.some.inj he').symm
        set c : TCell G := ⟨z - e.root - posOf e.tree (e.next / 2), v.2.1, decide (z ∉ σ.used),
          kidsOf (v.2.2.filterMap id)⟩ with hcell
        change i < e.next + 1 at hi
        change Present (Function.update e.tree e.next c) i at hpi
        change Function.update l.vert e.next w i ∈ l.arrivals ∪ K.toFinset ∧
          ppos m (Function.update l.vert e.next w i)
            = e.root + posOf (Function.update e.tree e.next c) i
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [Function.update_of_ne hi.ne, TreeVisits.posOf_update _ _ hi]
          obtain ⟨a1, a2⟩ := h.vert e hc i hi ((TreeVisits.present_update _ _ (by omega)).1 hpi)
          exact ⟨Finset.mem_union_left _ a1, a2⟩
        · rw [Function.update_self, posOf_parent _ h2, TreeVisits.posOf_update _ _ hpar, Function.update_self]
          refine ⟨Finset.mem_union_left _ hwA, ?_⟩
          rw [hwz, hcell]
          dsimp only
          rw [add_sub_cancel, add_sub_cancel]

lemma pos_free {H : ℕ} {s : MStacks G} {m : PropMarks G} {σ : PState G} {l : Lab G}
    (hc : σ.cur = none) (hW : ∀ w ∈ words σ l, w ∈ l.arrivals) (h : PosInv m σ l)
    (hm : Agrees s (labStep H s σ l).reads m) : PosInv m (step H s σ) (labStep H s σ l) := by
  have hnocur : ∀ e : Epoch G, σ.cur ≠ some e := fun e he => by simp [hc] at he
  cases hq : σ.queue with
  | cons y q =>
    have hQ := h.queue
    rw [hq] at hQ
    obtain ⟨w, lq, hwq, hwy, hlq⟩ := List.map_eq_cons_iff.1 hQ
    have hwA : w ∈ l.arrivals := hW w (by simp [words, hwq])
    set v := visitAt s y (σ.log.count y) (σ.bit y) with hv
    set K := kidWords v.2.2 w with hK
    set T := v.2.2.filterMap id with hT
    have hstep : step H s σ = queueStep s σ y q := by simp only [step, hc, hq]
    have hlab : labStep H s σ l = { l with
        queue := lq ++ ((T.zip K).filter fun p => decide (p.1 ∈ insert y σ.used)).map Prod.snd
        waiting := l.waiting
          ++ ((T.zip K).filter fun p => decide (p.1 ∉ insert y σ.used)).map Prod.snd
        arrivals := l.arrivals ∪ K.toFinset
        reads := l.reads ++ readsOf s y (σ.log.count y) v.1 w } := by
      simp only [labStep, hc, hq, hwq, List.headD_cons, List.tail_cons, visitSite, ← hv, ← hK,
        ← hT]
    rw [hlab] at hm
    have hvp := visit_pos s y (σ.log.count y) (σ.bit y) w m
      (fun q hq => hm q (List.mem_append_right _ hq)) (h.arr w hwA) hwy
    rw [← hv, ← hK, ← hT] at hvp
    obtain ⟨g1, g2⟩ := h.grow hwA hwy hvp.2
    have hz : ∀ p : G → Bool, (((T.zip K).filter fun x => p x.1).map Prod.snd).map (ppos m)
        = T.filter p := by
      intro p
      have : T.zip K = K.map fun u => (ppos m u, u) := by
        rw [← hvp.1]
        exact List.ext_getElem (by simp) fun i _ _ => by simp
      rw [this, List.filter_map, List.map_map, ← hvp.1, List.filter_map]
      simp [Function.comp_def]
    rw [hstep, hlab]
    refine ⟨g1, ?_, ?_, fun e he => absurd he (hnocur e), fun e he => absurd he (hnocur e), g2⟩
    · change (lq ++ _).map (ppos m) = q ++ T.filter fun x => decide (x ∈ insert y σ.used)
      rw [List.map_append, hlq, hz fun x => decide (x ∈ insert y σ.used)]
    · change (l.waiting ++ _).map (ppos m)
        = σ.waiting ++ T.filter fun x => decide (x ∉ insert y σ.used)
      rw [List.map_append, h.waiting, hz fun x => decide (x ∉ insert y σ.used)]
  | nil =>
    have hlq : l.queue = [] := by
      have := h.queue
      rw [hq] at this
      exact List.map_eq_nil_iff.1 this
    cases hw : σ.waiting with
    | nil =>
      have h1 : step H s σ = σ := by simp only [step, hc, hq, hw]
      have h2 : labStep H s σ l = l := by simp only [labStep, hc, hq, hw]
      rw [h1, h2]
      exact h
    | cons x rest =>
      have hQ := h.waiting
      rw [hw] at hQ
      obtain ⟨w, lw, hww, hwx, hlw⟩ := List.map_eq_cons_iff.1 hQ
      have hwA : w ∈ l.arrivals := hW w (by simp [words, hww])
      by_cases hx : x ∈ σ.used
      · have h1 : step H s σ = { σ with queue := [x], waiting := rest } := by
          simp only [step, hc, hq, hw, hx, ite_true]
        have h2 : labStep H s σ l = { l with queue := [w], waiting := lw } := by
          simp only [labStep, hc, hq, hw, hx, ite_true, hww, List.headD_cons, List.tail_cons]
        rw [h1, h2]
        refine ⟨h.arr, ?_, hlw, fun e he => absurd he (hnocur e),
          fun e he => absurd he (hnocur e), h.used⟩
        change [ppos m w] = [x]
        rw [hwx]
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
        rw [h2] at hm
        have hvp := visit_pos s x (σ.log.count x) (σ.bit x) w m
          (fun q hq => hm q (List.mem_append_right _ hq)) (h.arr w hwA) hwx
        rw [← hv, ← hK] at hvp
        obtain ⟨g1, g2⟩ := h.grow hwA hwx hvp.2
        rw [h1, h2]
        refine ⟨g1, h.queue, hlw, fun e' he' => ?_, fun e' he' i hi hpi => ?_, g2⟩
        · obtain rfl := (Option.some.inj he').symm
          intro i
          change (Function.update (fun _ => []) 1 K i).map (ppos m)
            = Function.update (fun _ => []) 1 (v.2.2.filterMap id) i
          rcases eq_or_ne i 1 with rfl | hi
          · rw [Function.update_self, Function.update_self]
            exact hvp.1
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
            rfl
        · obtain rfl := (Option.some.inj he').symm
          obtain rfl : i = 1 := (present_two _ i hi).1 hpi
          change Function.update (fun _ => []) 1 w 1 ∈ l.arrivals ∪ K.toFinset ∧
            ppos m (Function.update (fun _ => []) 1 w 1) = x + 0
          rw [Function.update_self, add_zero]
          exact ⟨Finset.mem_union_left _ hwA, hwx⟩

/-! ## All steps -/

lemma reads_prefix (H : ℕ) (s : MStacks G) (σ : PState G) (l : Lab G) :
    l.reads ⊆ (labStep H s σ l).reads := by
  unfold labStep
  dsimp only
  repeat' split
  all_goals first
    | exact List.Subset.refl _
    | exact List.subset_append_left _ _

lemma posInv_start (m : PropMarks G) (s : MStacks G) (a : G → Bool) :
    PosInv m (start a (Pi.single 0 1)) (labStart : Lab G) := by
  have hlen : 1 = (start a (Pi.single (0 : G) 1)).waiting.length :=
    (domInv_start s a).1.waiting
  have h0 : ∀ y ∈ (start a (Pi.single (0 : G) 1)).waiting, y = 0 := by
    intro y hy
    simp only [start, List.mem_flatMap, List.mem_replicate] at hy
    obtain ⟨x, -, hx, rfl⟩ := hy
    by_contra hne
    exact hx (Pi.single_eq_of_ne hne _)
  refine ⟨fun w hw => ?_, rfl, ?_, fun e he => absurd he (by simp [start]),
    fun e he => absurd he (by simp [start]), fun x hx => absurd hx (by simp [start])⟩
  · obtain rfl : w = [] := by simpa [labStart] using hw
    exact fun k hk => absurd hk (Nat.not_lt_zero _)
  · obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hlen.symm
    have hy0 : y = 0 := h0 y (hy ▸ List.mem_cons_self)
    rw [hy, hy0]
    simp [labStart, ppos]

theorem DomPosPiece_holds : DomPosPiece := by
  intro reads link G _ _ _ H s a n hH σ l m hm
  have inv : ∀ n, Agrees s (labRun H s a n).2.reads m →
      PosInv m (labRun H s a n).1 (labRun H s a n).2 := by
    intro n
    induction n with
    | zero => exact fun _ => posInv_start m s a
    | succ n ih =>
      rw [labRun_succ]
      intro hm
      have hI := ih fun q hq => hm q (reads_prefix H s _ _ hq)
      have hW := (reads G H s a n hH).2.2.2.2.2.1
      have hσ := labRun_fst H s a n
      cases hc : (labRun H s a n).1.cur with
      | none => exact pos_free hc hW hI hm
      | some e =>
        have hG := link G H s a (Pi.single 0 1) n
        have hT := LinkTodoPiece_holds GoodFactsPiece_holds link G H s a (Pi.single 0 1) n hH
        unfold stateSeq at hσ
        rw [← hσ] at hG hT
        have he : e ∈ allTrees (labRun H s a n).1 := by simp [allTrees, hc]
        exact pos_tree hc (hG.2.2.1 e he).1 hT hW hI hm
  have h := inv n hm
  exact ⟨h.arr, h.queue, h.waiting, fun e he => ⟨h.todo e he, h.vert e he⟩, h.used⟩

end Forest
end ArwLongrange
