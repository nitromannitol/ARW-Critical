/-
The forest process on the torus only makes legal topplings of the model: its configuration after
the topplings in the log is given by the particles still to be handled and the stored bits.
-/
import LongRange.Forest.State
import LongRange.Model.RunPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-! ## Moves of the model from a configuration `initConf` -/

omit [AddCommGroup G] in
lemma arrive_initConf (q : G → ℕ) (b : G → Bool) (z : G) :
    Function.update (initConf q b) z (arrive (initConf q b z))
      = initConf (q + Pi.single z 1) b := by
  funext x
  rcases eq_or_ne x z with rfl | hx
  · rw [Function.update_self]
    rcases Nat.eq_zero_or_pos (q x) with h | h <;> cases hb : b x <;>
      simp [initConf, arrive, h, hb, Nat.pos_iff_ne_zero.1]
  · simp [initConf, hx]

omit [AddCommGroup G] in
lemma move_jump {q : G → ℕ} {b : G → Bool} {y : G} (hq : 1 ≤ q y) (hb : b y = false)
    (o : Option G) : move y (some o) (initConf q b)
      = initConf (fun x => q x - (Pi.single y 1 : G → ℕ) x + o.toList.count x) b := by
  have hl : leave (initConf q b) y = initConf (q - Pi.single y 1) b := by
    funext x
    unfold leave
    rcases eq_or_ne x y with rfl | hx
    · have h1 : initConf q b x = some (q x) := by
        simp [initConf, hb, Nat.one_le_iff_ne_zero.1 hq]
      rw [Function.update_self, h1]
      rcases eq_or_ne (q x - 1) 0 with h | h <;> simp [initConf, hb, h, actives]
    · simp [initConf, hx]
  rcases o with _ | z
  · show leave (initConf q b) y = _
    rw [hl]
    rfl
  · show Function.update (leave (initConf q b) y) z (arrive (leave (initConf q b) y z)) = _
    rw [hl, arrive_initConf]
    congr 1
    funext x
    rcases eq_or_ne x z with rfl | h
    · simp
    · simp [h, h.symm]

omit [AddCommGroup G] in
lemma move_sleep {q : G → ℕ} {b : G → Bool} {y : G} (hq : 1 ≤ q y) (hb : b y = false) :
    move y none (initConf q b) = initConf (q - Pi.single y 1) (Function.update b y true) := by
  funext x
  show Function.update (initConf q b) y (sleepTry (initConf q b y)) x = _
  rcases eq_or_ne x y with rfl | hx
  · have h1 : initConf q b x = some (q x) := by
      simp [initConf, hb, Nat.one_le_iff_ne_zero.1 hq]
    rw [Function.update_self, h1]
    obtain ⟨k, hk⟩ : ∃ k, q x = k + 1 := ⟨q x - 1, by omega⟩
    cases k <;> simp [initConf, hk, sleepTry]
  · rw [Function.update_of_ne hx]
    simp [initConf, hx]

omit [AddCommGroup G] in
/-- With a sleeper and one more particle a sleep has no effect. -/
lemma move_sleep_two {q : G → ℕ} {b : G → Bool} {y : G} (hq : 1 ≤ q y) (hb : b y = true) :
    move y none (initConf q b) = initConf q b := by
  show Function.update (initConf q b) y (sleepTry (initConf q b y)) = _
  have h1 : initConf q b y = some (q y + 1) := by
    simp [initConf, hb, Nat.one_le_iff_ne_zero.1 hq]
  obtain ⟨k, hk⟩ : ∃ k, q y = k + 1 := ⟨q y - 1, by omega⟩
  have h2 : sleepTry (initConf q b y) = initConf q b y := by
    rw [h1, hk]
    rfl
  rw [h2, Function.update_eq_self]

omit [AddCommGroup G] in
/-- A sleeper with one more particle: both are active. -/
lemma initConf_wake {q : G → ℕ} {b : G → Bool} {y : G} (hq : 1 ≤ q y) (hb : b y = true) :
    initConf q b = initConf (q + Pi.single y 1) (Function.update b y false) := by
  funext x
  rcases eq_or_ne x y with rfl | hx
  · simp [initConf, hb, Nat.one_le_iff_ne_zero.1 hq]
  · simp [initConf, hx]

/-! ## Legal topplings -/

/-- `l` is legal and leads to `q` particles to be handled and the stored bits `b`. -/
def Tr (s : MStacks G) (η : Conf G) (l : List G) (q : G → ℕ) (b : G → Bool) : Prop :=
  TLegal (fun _ => 1) s η l ∧ (mrun s η l).1 = initConf q b

variable {s : MStacks G} {η : Conf G} {l : List G} {q : G → ℕ} {b : G → Bool} {y : G}

omit [AddCommGroup G] in
lemma tr_step (h : Tr s η l q b) (hq : 1 ≤ q y) {q' : G → ℕ} {b' : G → Bool}
    (hm : move y (s y (l.count y)) (initConf q b) = initConf q' b') :
    Tr s η (l ++ [y]) q' b' := by
  obtain ⟨-, h2, h3, -⟩ := RunPiece_holds G s η
  refine ⟨(h3 _ l y).2 ⟨h.1, ?_⟩, by rw [h2, h.2, hm]⟩
  have : 1 ≤ actives (initConf q b y) := by
    simp only [initConf, ite_eq_right (Nat.one_le_iff_ne_zero.1 hq), actives, Option.getD_some]
    omega
  rw [h.2]
  exact_mod_cast this

omit [AddCommGroup G] in
lemma tr_oneLeft (h : Tr s η l q b) (hq : 1 ≤ q y) (hb : b y = false) :
    (oneLeft s y (l.count y)).1 = 1 ∧
      Tr s η (l ++ [y]) (fun x => q x - (Pi.single y 1 : G → ℕ) x
          + ((oneLeft s y (l.count y)).2.2.filterMap id).count x)
        (Function.update b y (oneLeft s y (l.count y)).2.1) := by
  unfold oneLeft
  split
  · rename_i hs
    exact ⟨rfl, tr_step h hq (by rw [hs]; exact move_sleep hq hb)⟩
  · rename_i o hs
    refine ⟨rfl, tr_step h hq ?_⟩
    rw [hs, move_jump hq hb, show Function.update b y false = b by
      rw [← hb, Function.update_eq_self]]
    cases o <;> rfl

omit [AddCommGroup G] [DecidableEq G] in
lemma nextJump_spec (hs : Sinks s) (y : G) (i : ℕ) :
    s y (i + nextJump s y i) ≠ none ∧ ∀ j < nextJump s y i, s y (i + j) = none := by
  classical
  have hex : ∃ j, s y (i + j) ≠ none := by
    obtain ⟨j, hj, h⟩ := hs y i
    exact ⟨j - i, by rw [Nat.add_sub_cancel' hj, h]; simp⟩
  unfold nextJump
  rw [dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun j hj => not_not.1 (Nat.find_min hex hj)⟩

omit [AddCommGroup G] [DecidableEq G] in
lemma visitAt_pos (hs : Sinks s) (y : G) (i : ℕ) (a : Bool) : 1 ≤ (visitAt s y i a).1 := by
  have h1 : ∀ k, (oneLeft s y k).1 = 1 := fun k => by
    unfold oneLeft
    split <;> rfl
  unfold visitAt
  split
  · split
    · rename_i h
      exact absurd h (nextJump_spec hs y i).1
    · dsimp only
      omega
  · rw [h1]

omit [AddCommGroup G] in
lemma tr_visit (hs : Sinks s) (h : Tr s η l q b) (hq : 1 ≤ q y) :
    Tr s η (l ++ List.replicate (visitAt s y (l.count y) (b y)).1 y)
      (fun x => q x - (Pi.single y 1 : G → ℕ) x
        + ((visitAt s y (l.count y) (b y)).2.2.filterMap id).count x)
      (Function.update b y (visitAt s y (l.count y) (b y)).2.1) := by
  cases hb : b y
  · have h1 := tr_oneLeft h hq hb
    simp only [visitAt, Bool.false_eq_true, ite_false]
    rw [h1.1]
    exact h1.2
  obtain ⟨hn, hsl⟩ := nextJump_spec hs y (l.count y)
  set n := nextJump s y (l.count y) with hndef
  -- the sleeps before the next jump have no effect
  have hsleeps : ∀ m ≤ n, Tr s η (l ++ List.replicate m y) q b := by
    intro m
    induction m with
    | zero => exact fun _ => by simpa using h
    | succ m ih =>
      intro hm
      rw [List.replicate_succ', ← List.append_assoc]
      refine tr_step (ih (by omega)) hq ?_
      rw [List.count_append, List.count_replicate_self, hsl m (by omega)]
      exact move_sleep_two hq hb
  have h1 := hsleeps n le_rfl
  have hc : (l ++ List.replicate n y).count y = l.count y + n := by simp
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hn
  set b' := Function.update b y false with hb'
  have hb'y : b' y = false := Function.update_self _ _ _
  have h2 : Tr s η (l ++ List.replicate n y ++ [y]) (fun x => q x + t.toList.count x) b' := by
    refine tr_step h1 hq ?_
    rw [hc, ht, initConf_wake hq hb, ← hb', move_jump (by simp) hb'y]
    congr 1
    funext x
    simp
  have hc2 : (l ++ List.replicate n y ++ [y]).count y = l.count y + n + 1 := by
    rw [List.count_append, hc]
    simp
  have h3 := tr_oneLeft (y := y) h2 (le_trans hq (Nat.le_add_right _ _)) hb'y
  rw [hc2] at h3
  have hv : visitAt s y (l.count y) true
      = (n + 1 + 1, (oneLeft s y (l.count y + n + 1)).2.1,
          t :: (oneLeft s y (l.count y + n + 1)).2.2) := by
    simp only [visitAt, ite_true, ← hndef, ht, h3.1]
  have hlist : l ++ List.replicate (n + 1 + 1) y = l ++ List.replicate n y ++ [y] ++ [y] := by
    simp [List.replicate_succ', List.append_assoc]
  rw [hv]
  dsimp only
  rw [hlist]
  have hbit : ∀ c, Function.update b y c = Function.update b' y c := fun c =>
    (Function.update_idem _ _ _).symm
  rw [hbit]
  convert h3.2 using 1
  funext x
  have ht' : (t :: (oneLeft s y (l.count y + n + 1)).2.2).filterMap id
      = t.toList ++ (oneLeft s y (l.count y + n + 1)).2.2.filterMap id := by
    cases t <;> rfl
  rw [ht', List.count_append]
  have : (Pi.single y 1 : G → ℕ) x ≤ q x := by
    rcases eq_or_ne x y with rfl | hx
    · simpa using hq
    · simp [hx]
  omega

/-! ## The invariant of legality -/

variable [Fintype G]

omit [AddCommGroup G] [Fintype G] in
lemma count_todo (f : ℕ → List G) (n : ℕ) (x : G) :
    ((List.range n).flatMap f).count x = ∑ i ∈ Finset.range n, (f i).count x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma length_todo (f : ℕ → List G) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma sum_upd (φ : List G → ℕ) (f : ℕ → List G) {n v : ℕ} (hv : v < n) (t : List G) :
    ∑ i ∈ Finset.range n, φ (Function.update f v t i) + φ (f v)
      = ∑ i ∈ Finset.range n, φ (f i) + φ t := by
  have hm := Finset.mem_range.2 hv
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ (fun i => φ (f i)) hm,
    Function.update_self, Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  omega

omit [AddCommGroup G] [Fintype G] in
lemma count_split (t : List G) (p : G → Prop) [DecidablePred p] (x : G) :
    (t.filter fun z => decide (p z)).count x + (t.filter fun z => decide (¬ p z)).count x
      = t.count x := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    by_cases h : p z <;> simp [h, List.count_cons] <;> simp at ih <;> omega

/-- The log is legal and leads to the particles of `σ`, and the used sites are its sites. -/
def Leg (s : MStacks G) (η : Conf G) (σ : PState G) : Prop :=
  Tr s η σ.log (pending σ) σ.bit ∧ σ.used = σ.log.toFinset

omit [AddCommGroup G] [Fintype G] in
lemma leg_same {σ σ' : PState G} (h : Leg s η σ) (h1 : σ'.log = σ.log) (h2 : σ'.bit = σ.bit)
    (h3 : σ'.used = σ.used) (h4 : ∀ x, pending σ' x = pending σ x) : Leg s η σ' := by
  unfold Leg
  rw [h1, h2, h3, funext h4]
  exact h

omit [AddCommGroup G] [Fintype G] in
/-- A step which visits `y`, one of the particles to be handled being there. -/
lemma leg_visit (hs : Sinks s) {σ σ' : PState G} (h : Leg s η σ) (hy : 1 ≤ pending σ y)
    (h1 : σ'.log = (visitSite s σ y).1.log) (h2 : σ'.bit = (visitSite s σ y).1.bit)
    (h3 : σ'.used = (visitSite s σ y).1.used)
    (h4 : ∀ x, pending σ' x + (Pi.single y 1 : G → ℕ) x
      = pending σ x + (visitSite s σ y).2.2.count x) : Leg s η σ' := by
  have hq : pending σ' = fun x => pending σ x - (Pi.single y 1 : G → ℕ) x
      + (visitSite s σ y).2.2.count x := by
    funext x
    have := h4 x
    have : (Pi.single y 1 : G → ℕ) x ≤ pending σ x := by
      rcases eq_or_ne x y with rfl | hx
      · simpa using hy
      · simp [hx]
    omega
  refine ⟨by rw [h1, h2, hq]; exact tr_visit hs h.1 hy, ?_⟩
  rw [h3, h1]
  show insert y σ.used = (σ.log ++ List.replicate _ y).toFinset
  have hpos := visitAt_pos hs y (σ.log.count y) (σ.bit y)
  rw [h.2]
  ext x
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_replicate]
  constructor
  · rintro (rfl | hx)
    · exact Or.inr ⟨by omega, rfl⟩
    · exact Or.inl hx
  · rintro (hx | hx)
    · exact Or.inr hx
    · exact Or.inl hx.2

lemma leg_step (hs : Sinks s) {H : ℕ} {σ : PState G} (hI : Inv H σ)
    (hD : ∀ e ∈ (step H s σ).done, ∀ i, e.todo i = []) (h : Leg s η σ) :
    Leg s η (step H s σ) := by
  have hp : ∀ (τ : PState G) x, pending τ x
      = τ.waiting.count x + τ.queue.count x + (curTodo τ).count x := fun τ x => by
    simp [pending, List.count_append, add_assoc]
  unfold step at hD ⊢
  split
  · rename_i e hc
    rw [hc] at hD
    dsimp only at hD
    have hC := hI.2 e hc
    have h2 := (hI.1.2.2.1 e (by simp [allTrees, hc])).1
    have hct : ∀ x, (curTodo σ).count x = ∑ i ∈ Finset.range e.next, (e.todo i).count x :=
      fun x => by
        rw [curTodo, hc]
        exact count_todo _ _ _
    have hskip : Leg s η { σ with cur := some { e with next := e.next + 1 } } := by
      refine leg_same h rfl rfl rfl fun x => ?_
      rw [hp, hp, hct]
      congr 1
      show ((List.range (e.next + 1)).flatMap e.todo).count x = _
      rw [count_todo, Finset.sum_range_succ, hC.1 _ le_rfl, List.count_nil, add_zero]
    unfold treeStep at hD ⊢
    split_ifs at hD ⊢ with hnb hpr
    · refine leg_same h rfl rfl rfl fun x => ?_
      have h0 : ∀ i, e.todo i = [] := hD e (List.mem_append_right _ List.mem_cons_self)
      rw [hp, hp, hct, Finset.sum_eq_zero fun i _ => by rw [h0, List.count_nil]]
      rfl
    swap
    · exact hskip
    cases htd : e.todo (e.next / 2) with
    | nil => exact hskip
    | cons z rest =>
      have hv : e.next / 2 < e.next := by omega
      have hu : ∀ x, ∑ i ∈ Finset.range e.next,
            (Function.update e.todo (e.next / 2) rest i).count x + (z :: rest).count x
          = (curTodo σ).count x + rest.count x := fun x => by
        rw [hct, ← htd]
        exact sum_upd (List.count x) e.todo hv rest
      dsimp only
      split_ifs
      · refine leg_same h rfl rfl rfl fun x => ?_
        rw [hp, hp]
        show σ.waiting.count x + (σ.queue ++ [z]).count x
          + ((List.range e.next).flatMap (Function.update e.todo (e.next / 2) rest)).count x = _
        rw [count_todo, List.count_append, List.count_singleton]
        have := hu x
        rw [List.count_cons] at this
        omega
      · have hz : 1 ≤ pending σ z := by
          have h1 : (e.todo (e.next / 2)).count z
              ≤ ∑ i ∈ Finset.range e.next, (e.todo i).count z :=
            Finset.single_le_sum (f := fun i => (e.todo i).count z) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 hv)
          rw [htd, List.count_cons_self, ← hct] at h1
          rw [hp]
          omega
        refine leg_visit hs h hz rfl rfl rfl fun x => ?_
        set w := (visitSite s σ z).2.2
        have hnew : ∑ i ∈ Finset.range (e.next + 1),
              (Function.update (Function.update e.todo (e.next / 2) rest) e.next w i).count x
            = ∑ i ∈ Finset.range e.next,
                (Function.update e.todo (e.next / 2) rest i).count x + w.count x := by
          rw [Finset.sum_range_succ, Function.update_self,
            Finset.sum_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]]
        have hsing : (Pi.single z 1 : G → ℕ) x = [z].count x := by
          rcases eq_or_ne x z with rfl | h
          · simp
          · simp [h, h.symm]
        rw [hp, hp]
        show σ.waiting.count x + σ.queue.count x + ((List.range (e.next + 1)).flatMap
          (Function.update (Function.update e.todo (e.next / 2) rest) e.next w)).count x + _ = _
        rw [count_todo, hnew, hsing]
        have := hu x
        rw [List.count_cons] at this
        rw [List.count_singleton]
        omega
  rename_i hc
  have h0 : curTodo σ = [] := by rw [curTodo, hc]; rfl
  split
  · rename_i y q' hq
    have hy : 1 ≤ pending σ y := by
      rw [hp, hq, List.count_cons_self]
      omega
    refine leg_visit hs h hy rfl rfl rfl fun x => ?_
    have h1 : curTodo (queueStep s σ y q') = [] := by
      show curTodo { (visitSite s σ y).1 with queue := _, waiting := _ } = []
      simp [curTodo, visitSite, hc]
    rw [hp, hp, h1, h0, hq]
    have h2 := count_split (visitSite s σ y).2.2 (· ∈ (visitSite s σ y).1.used) x
    show (σ.waiting ++ _).count x + (q' ++ _).count x + _ + _ = _
    rw [List.count_append, List.count_append, List.count_cons]
    simp only [Pi.single_apply, List.count_nil, beq_iff_eq, eq_comm (a := y)]
    omega
  rename_i hq
  split
  · exact h
  rename_i x w hw
  split_ifs
  · refine leg_same h rfl rfl rfl fun z => ?_
    rw [hp, hp, hq, hw]
    show w.count z + [x].count z + (curTodo σ).count z = _
    simp [List.count_cons]
  · have hx : 1 ≤ pending σ x := by
      rw [hp, hw, List.count_cons_self]
      omega
    refine leg_visit hs h hx rfl rfl rfl fun z => ?_
    have h1 : curTodo (rootStep s σ x w) = (visitSite s σ x).2.2 := by
      show (List.range 2).flatMap (Function.update (fun _ => []) 1 _) = _
      simp [List.range_succ]
    have h2 : (rootStep s σ x w).queue = [] := hq
    rw [hp, hp, h1, h2, h0, hq, hw]
    show w.count z + _ + _ + _ = _
    simp only [Pi.single_apply, List.count_cons, List.count_nil, beq_iff_eq, eq_comm (a := x)]
    omega

omit [AddCommGroup G] in
lemma leg_start (a : G → Bool) (β : G → ℕ) : Leg s (initConf β a) (start a β) := by
  have h : pending (start a β) = β := by
    funext x
    simp [pending, start, curTodo, List.count_flatMap, Function.comp_def,
      Finset.sum_map_toList, List.count_replicate]
  refine ⟨?_, rfl⟩
  rw [h]
  exact ⟨fun k hk => by simp [start] at hk, rfl⟩

theorem LinkLegalPiece_holds : LinkLegalPiece := by
  intro _ _ hT G _ _ _ H s a β n hH hs
  have h : ∀ n, Leg s (initConf β a) ((step H s)^[n] (start a β)) := by
    intro n
    induction n with
    | zero => exact leg_start a β
    | succ n ih =>
      have hD := (hT G H s a β (n + 1) hH).2
      rw [Function.iterate_succ_apply'] at hD ⊢
      exact leg_step hs (inv_iterate H s a β n) (fun e he i => (hD e he i).1) ih
  exact ⟨(h n).1.1, (h n).1.2, (h n).2⟩

end Forest
end ArwLongrange
