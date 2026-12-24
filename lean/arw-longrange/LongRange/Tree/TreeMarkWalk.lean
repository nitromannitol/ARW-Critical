/-
For fixed marks, `explore` is the visit of the vertices in the order of the heap numbers
(lines 101-105): the address of a heap number, one visit as a function of its mark, and the
identification of the two processes.
-/
import LongRange.Tree.Heap

namespace ArwLongrange.TreeMark

open ArwLongrange ArwLongrange.TreeVisits ArwMonotonicity

variable {d h : ℕ}

/-- The address of the vertex with heap number `j`. -/
def addr (j : ℕ) : List (Fin 2) :=
  if j ≤ 1 then [] else addr (j / 2) ++ [Fin.ofNat 2 j]

/-- The heap number of an address. -/
def heap (w : List (Fin 2)) : ℕ := w.foldl (fun n c => 2 * n + (c : ℕ)) 1

lemma addr_one : addr 1 = [] := by
  rw [addr]
  simp

lemma addr_child {n c : ℕ} (hn : 1 ≤ n) (hc : c < 2) :
    addr (2 * n + c) = addr n ++ [Fin.ofNat 2 c] := by
  have e : Fin.ofNat 2 (2 * n + c) = Fin.ofNat 2 c :=
    Fin.ext (by simp [Nat.add_mod])
  rw [addr, ite_eq_right (by omega : ¬ 2 * n + c ≤ 1), show (2 * n + c) / 2 = n by omega, e]

lemma heap_snoc (w : List (Fin 2)) (c : Fin 2) : heap (w ++ [c]) = 2 * heap w + c := by
  simp [heap]

lemma one_le_heap (w : List (Fin 2)) : 1 ≤ heap w := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w c ih =>
    rw [heap_snoc]
    omega

lemma addr_heap (w : List (Fin 2)) : addr (heap w) = w := by
  induction w using List.reverseRecOn with
  | nil => exact addr_one
  | append_singleton w c ih =>
    rw [heap_snoc, addr_child (one_le_heap w) c.isLt, ih]
    congr 2
    exact Fin.ext (by simp [])

lemma heap_addr {j : ℕ} (hj : 1 ≤ j) : heap (addr j) = j := by
  refine heapInd (C := fun j => heap (addr j) = j) ?_ (fun i c hi hc ih => ?_) j hj
  · rw [addr_one]
    rfl
  · rw [addr_child hi hc, heap_snoc, ih, Fin.val_ofNat, Nat.mod_eq_of_lt hc]

lemma length_addr {j : ℕ} (hj : 1 ≤ j) : (addr j).length = Nat.log2 j := by
  refine heapInd (C := fun j => (addr j).length = Nat.log2 j) ?_ (fun i c hi hc ih => ?_) j hj
  · rw [addr_one]
    decide
  · rw [addr_child hi hc, log2_child hi hc, List.length_append, ih, List.length_singleton]

lemma addr_div_prefix (j k : ℕ) : addr (j / 2 ^ k) <+: addr j := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine List.IsPrefix.trans ?_ ih
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    generalize j / 2 ^ k = n
    by_cases hn : n ≤ 1
    · have : n / 2 = 0 := by omega
      rw [this, addr, ite_eq_left (by omega : 0 ≤ 1)]
      exact List.nil_prefix
    · conv_rhs => rw [addr, ite_eq_right hn]
      exact List.prefix_append _ _

lemma log2_div (j k : ℕ) : Nat.log2 (j / 2 ^ k) = Nat.log2 j - k := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base_pow]

lemma one_le_div_pow {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ Nat.log2 j) : 1 ≤ j / 2 ^ k :=
  (Nat.one_le_div_iff (by positivity)).2
    ((Nat.pow_le_pow_right two_pos hk).trans (Nat.log2_self_le (by omega)))

lemma prefix_iff_under {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) : addr a <+: addr j ↔ Under a j := by
  unfold Under
  constructor
  · intro H
    have hl : Nat.log2 a ≤ Nat.log2 j := by
      simpa only [length_addr ha, length_addr hj] using H.length_le
    have h1 : 1 ≤ j / 2 ^ (Nat.log2 j - Nat.log2 a) := one_le_div_pow hj (Nat.sub_le _ _)
    have e : addr (j / 2 ^ (Nat.log2 j - Nat.log2 a)) = addr a := by
      refine (List.prefix_of_prefix_length_le (addr_div_prefix _ _) H ?_).eq_of_length ?_ <;>
        rw [length_addr h1, length_addr ha, log2_div] <;> omega
    rw [← heap_addr h1, e, heap_addr ha]
  · intro H
    have := addr_div_prefix j (Nat.log2 j - Nat.log2 a)
    rwa [H] at this

/-- The address of the ancestor `h` generations up is the address without its last `h` letters. -/
lemma take_addr {m : ℕ} (hm : 1 ≤ m) (h : ℕ) :
    (addr m).take ((addr m).length - h) = addr (max 1 (m / 2 ^ h)) := by
  rcases le_or_gt h (Nat.log2 m) with hh | hh
  · have h1 := one_le_div_pow hm hh
    rw [max_eq_right h1, List.prefix_iff_eq_take.1 (addr_div_prefix m h), length_addr h1,
      length_addr hm, log2_div]
  · have e : m / 2 ^ h = 0 := Nat.div_eq_of_lt
      (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos hh))
    rw [e, show max 1 0 = 1 from rfl, addr_one, length_addr hm,
      show Nat.log2 m - h = 0 by omega, List.take_zero]

/-! ## One visit as a function of its mark -/

/-- The number of children of a visit which reads `a` and stores `b`, at retention `1`. -/
def kidsOf (a b : Bool) : Fin 3 := Fin.ofNat 3 (1 + a.toNat - b.toNat)

lemma val_kidsOf (a b : Bool) : (kidsOf a b : ℕ) = 1 + a.toNat - b.toNat := by
  cases a <;> cases b <;> rfl

/-- The record of vertex `m` when its mark is `u`. -/
def cell (h : ℕ) (t : ℕ → TCell (Site d)) (m : ℕ) (u : Mark d) : TCell (Site d) :=
  let o := lastBitBack h t m (posOf t (m / 2) + u.2.2)
  ⟨u.2.2, u.2.1, o.isNone, kidsOf (o.getD u.1) u.2.1⟩

def step (h : ℕ) (m : ℕ) (t : ℕ → TCell (Site d)) (u : Mark d) : ℕ → TCell (Site d) :=
  if Present t m then Function.update t m (cell h t m u) else t

def root (u : Mark d) : ℕ → TCell (Site d) :=
  Function.update (fun _ => blank) 1 ⟨0, u.2.1, true, kidsOf u.1 u.2.1⟩

def run (h : ℕ) (ω : List (Fin 2) → Mark d) (l : List ℕ) (t : ℕ → TCell (Site d)) :
    ℕ → TCell (Site d) :=
  l.foldl (fun t m => step h m t (ω (addr m))) t

/-- The tree after the vertices `1, …, N` have been visited. -/
def tree (h : ℕ) (ω : List (Fin 2) → Mark d) (N : ℕ) : ℕ → TCell (Site d) :=
  run h ω (List.range' 2 (N - 1)) (root (ω []))

lemma tree_succ (ω : List (Fin 2) → Mark d) {N : ℕ} (hN : 1 ≤ N) :
    tree h ω (N + 1) = step h (N + 1) (tree h ω N) (ω (addr (N + 1))) := by
  unfold tree run
  rw [show N + 1 - 1 = N - 1 + 1 by omega, List.range'_1_concat, List.foldl_append,
    show 2 + (N - 1) = N + 1 by omega]
  rfl

/-! ## The two processes -/

/-- The processed vertices after the vertices up to `N`. -/
def doneL (t : ℕ → TCell (Site d)) (N : ℕ) : List (Visit d) :=
  ((List.range' 1 N).filter fun j => decide (Present t j)).reverse.map
    fun j => ⟨addr j, posOf t j, (t j).bit⟩

/-- The queue after the vertices up to `N`. -/
def queueL (ω : List (Fin 2) → Mark d) (t : ℕ → TCell (Site d)) (N : ℕ) :
    List (List (Fin 2) × Site d) :=
  ((List.range' (N + 1) (N + 1)).filter fun c => decide (Present t c)).map
    fun c => (addr c, posOf t (c / 2) + (ω (addr c)).2.2)

/-- The two children of `m` in the queue. -/
lemma filter_children (t : ℕ → TCell (Site d)) {m : ℕ} (hm : 1 ≤ m) (hp : Present t m) :
    (List.range' (2 * m) 2).filter (fun c => decide (Present t c))
      = (List.range ((t m).kids : ℕ)).map (2 * m + ·) := by
  have e : ∀ c < 2, decide (Present t (2 * m + c)) = decide (c < ((t m).kids : ℕ)) := fun c hc =>
    decide_eq_decide.2 (by rw [present_child t hm hc]; simp [hp])
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  rw [Nat.add_zero] at e0
  rw [show List.range' (2 * m) 2 = [2 * m, 2 * m + 1] from rfl, List.filter_cons,
    List.filter_cons, List.filter_nil, e0, e1]
  have h3 := (t m).kids.isLt
  obtain hk | hk | hk : ((t m).kids : ℕ) = 0 ∨ ((t m).kids : ℕ) = 1 ∨ ((t m).kids : ℕ) = 2 := by
    omega
  all_goals simp [hk, List.range_succ]

/-- The bit which `explore` reads is `lastBitBack`. -/
lemma find_done (t : ℕ → TCell (Site d)) {N : ℕ} (x : Site d) :
    ((doneL t N).find? fun v => decide (v.pos = x ∧
        (addr (N + 1)).take ((addr (N + 1)).length - h) <+: v.addr)).map Visit.bit
      = lastBitBack h t (N + 1) x := by
  have key : ∀ (p q : ℕ → Bool) (l : List ℕ), (∀ j ∈ l, p j = q j) → l.find? p = l.find? q := by
    intro p q l H
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.find?_cons, List.find?_cons, H a List.mem_cons_self,
        ih fun j hj => H j (List.mem_cons_of_mem _ hj)]
  have h0 : ¬ Present t 0 := fun H => absurd H.1 (by omega)
  unfold lastBitBack doneL
  rw [List.find?_map, Option.map_map, ← List.filter_reverse, List.find?_filter,
    show List.range (N + 1) = 0 :: List.range' 1 N by
      rw [List.range_eq_range', List.range'_succ],
    List.reverse_cons, List.find?_append,
    show [0].find? (fun j => decide (Present t j ∧ posOf t j = x ∧
      Under (max 1 ((N + 1) / 2 ^ h)) j)) = none by simp [h0], Option.or_none]
  congr 1
  refine key _ _ _ fun j hj => ?_
  have hj1 : 1 ≤ j := (List.mem_range'_1.1 (List.mem_reverse.1 hj)).1
  rw [Bool.eq_iff_iff]
  simp only [Function.comp, decide_eq_true_eq, 
    take_addr (by omega : 1 ≤ N + 1), prefix_iff_under (le_max_left 1 _) hj1]

/-- One step of `explore`, the bit which is read being `a`. -/
lemma explore_cons (ω : List (Fin 2) → Mark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) (rest : List (List (Fin 2) × Site d)) (a : Bool)
    (ha : ((done.find? fun v => decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr)).map
      Visit.bit).getD (ω w).1 = a) :
    explore h ω (done, (w, x) :: rest)
      = (⟨w, x, (ω w).2.1⟩ :: done, rest ++ (List.range (1 + a.toNat - (ω w).2.1.toNat)).map
          fun i => (w ++ [Fin.ofNat 2 i], x + (ω (w ++ [Fin.ofNat 2 i])).2.2)) := by
  subst ha
  simp only [explore]
  cases done.find? fun v => decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr) <;> rfl

/-- One step of `explore` when the next heap number is there. -/
lemma explore_present (ω : List (Fin 2) → Mark d) {N : ℕ} (hN : 1 ≤ N)
    (hp : Present (tree h ω N) (N + 1)) :
    explore h ω (doneL (tree h ω N) N, queueL ω (tree h ω N) N)
      = (doneL (tree h ω (N + 1)) (N + 1), queueL ω (tree h ω (N + 1)) (N + 1)) := by
  rw [tree_succ ω hN]
  set t := tree h ω N with ht
  set u := ω (addr (N + 1)) with hu
  set t' := step h (N + 1) t u with ht'
  have et : t' = Function.update t (N + 1) (cell h t (N + 1) u) := by
    rw [ht', step, ite_eq_left hp]
  set x := posOf t ((N + 1) / 2) + u.2.2 with hx
  have hpres : ∀ j < 2 * (N + 1), (Present t' j ↔ Present t j) := fun j hj => by
    rw [et, present_update t _ hj]
  have hpos : ∀ j < N + 1, posOf t' j = posOf t j := fun j hj => by
    rw [et, posOf_update t _ hj]
  have hcell : t' (N + 1) = cell h t (N + 1) u := by rw [et, Function.update_self]
  have hposm : posOf t' (N + 1) = x := by
    have e := posOf_child t' (v := (N + 1) / 2) (c := (N + 1) % 2) (by omega) (by omega)
    rw [Nat.div_add_mod] at e
    rw [e, hpos _ (by omega), hcell]
    rfl
  have hq : queueL ω t N = (addr (N + 1), x) ::
      (((List.range' (N + 2) N).filter fun c => decide (Present t c)).map
        fun c => (addr c, posOf t (c / 2) + (ω (addr c)).2.2)) := by
    rw [queueL, List.range'_succ, List.filter_cons, ite_eq_left (decide_eq_true hp), List.map_cons]
  rw [hq, explore_cons ω (doneL t N) (addr (N + 1)) x _ ((lastBitBack h t (N + 1) x).getD u.1)
    (by rw [find_done t x])]
  refine Prod.ext ?_ ?_
  · show _ :: doneL t N = doneL t' (N + 1)
    have hp' : Present t' (N + 1) := (hpres _ (by omega)).2 hp
    rw [doneL, doneL, List.range'_1_concat, List.filter_append, List.reverse_append,
      show 1 + N = N + 1 by omega, List.filter_cons, ite_eq_left (decide_eq_true hp'),
      List.filter_nil, List.reverse_singleton, List.singleton_append, List.map_cons, hposm, hcell]
    congr 1
    rw [List.filter_congr (q := fun j => decide (Present t j)) fun j hj =>
      decide_eq_decide.2 (hpres j (by have := (List.mem_range'_1.1 hj).2; omega))]
    refine List.map_congr_left fun j hj => ?_
    have := (List.mem_range'_1.1 (List.mem_filter.1 (List.mem_reverse.1 hj)).1).2
    rw [hpos j (by omega), et, Function.update_of_ne (by omega : j ≠ N + 1)]
  · show _ ++ _ = queueL ω t' (N + 1)
    rw [queueL, show List.range' (N + 1 + 1) (N + 1 + 1)
        = List.range' (N + 2) N ++ List.range' (2 * (N + 1)) 2 by
      rw [show 2 * (N + 1) = N + 2 + N by omega, List.range'_append_1],
      List.filter_append, List.map_append,
      filter_children t' (by omega) ((hpres _ (by omega)).2 hp), hcell, List.map_map]
    congr 1
    · rw [List.filter_congr (q := fun j => decide (Present t j)) fun j hj =>
        decide_eq_decide.2 (hpres j (by have := (List.mem_range'_1.1 hj).2; omega))]
      refine List.map_congr_left fun j hj => ?_
      have := (List.mem_range'_1.1 (List.mem_filter.1 hj).1).2
      rw [hpos (j / 2) (by omega)]
    · have ek : ((cell h t (N + 1) u).kids : ℕ)
          = 1 + ((lastBitBack h t (N + 1) x).getD u.1).toNat - u.2.1.toNat := val_kidsOf _ _
      rw [ek]
      refine List.map_congr_left fun i hi => ?_
      have hi2 : i < 2 := by
        have := List.mem_range.1 hi
        have := Bool.toNat_le ((lastBitBack h t (N + 1) x).getD u.1)
        omega
      simp only [Function.comp, addr_child (by omega : 1 ≤ N + 1) hi2,
        show (2 * (N + 1) + i) / 2 = N + 1 by omega, hposm]

/-- A heap number which is not there changes nothing. -/
lemma lists_absent (ω : List (Fin 2) → Mark d) {N : ℕ} (hN : 1 ≤ N)
    (hp : ¬ Present (tree h ω N) (N + 1)) :
    doneL (tree h ω (N + 1)) (N + 1) = doneL (tree h ω N) N ∧
      queueL ω (tree h ω (N + 1)) (N + 1) = queueL ω (tree h ω N) N := by
  rw [tree_succ ω hN, step, ite_eq_right hp]
  set t := tree h ω N
  constructor
  · rw [doneL, doneL, List.range'_1_concat, List.filter_append, show 1 + N = N + 1 by omega,
      List.filter_cons, ite_eq_right (by simpa using hp), List.filter_nil, List.append_nil]
  · have h2 : (List.range' (2 * (N + 1)) 2).filter (fun c => decide (Present t c)) = [] := by
      refine List.filter_eq_nil_iff.2 fun c hc => ?_
      have := List.mem_range'_1.1 hc
      obtain ⟨i, hi, rfl⟩ : ∃ i < 2, c = 2 * (N + 1) + i :=
        ⟨c - 2 * (N + 1), by omega, by omega⟩
      simp [present_child t (by omega : 1 ≤ N + 1) hi, hp]
    rw [queueL, queueL, show List.range' (N + 1 + 1) (N + 1 + 1)
        = List.range' (N + 2) N ++ List.range' (2 * (N + 1)) 2 by
      rw [show 2 * (N + 1) = N + 2 + N by omega, List.range'_append_1],
      List.filter_append, h2, List.append_nil, List.range'_succ (s := N + 1), List.filter_cons,
      ite_eq_right (by simpa using hp)]

end ArwLongrange.TreeMark
