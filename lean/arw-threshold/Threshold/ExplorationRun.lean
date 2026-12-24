/-
The exploration of the range (l. 211), first part: one toppling at a time, at the active site of
smallest number. The state is the list of toppled sites and the list of found sites in the order
of their discovery, the origin first.
-/
import Threshold.Pieces

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Explore

variable {d : ℕ}

/-! ## The choice of a site -/

/-- A fixed numbering of the sites. -/
noncomputable def code (x : Site d) : ℕ := (Countable.exists_injective_nat (Site d)).choose x

lemma code_injective : Function.Injective (code (d := d)) :=
  (Countable.exists_injective_nat (Site d)).choose_spec

lemma exists_code {f : Site d → ℕ} (h : ∃ x, 0 < f x) : ∃ k, ∃ x, code x = k ∧ 0 < f x :=
  h.elim fun x hx => ⟨code x, x, rfl, hx⟩

/-- The active site of smallest number, if there is an active site. -/
noncomputable def pick (f : Site d → ℕ) : Option (Site d) :=
  open Classical in
  if h : ∃ x, 0 < f x then some (Nat.find_spec (exists_code h)).choose else none

lemma pick_eq_none_iff (f : Site d → ℕ) : pick f = none ↔ ∀ x, f x = 0 := by
  unfold pick
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    exact ⟨fun h' => h'.elim, fun h' => absurd hx (by rw [h' x]; simp)⟩
  · exact ⟨fun _ x => Nat.eq_zero_of_not_pos fun hx => h ⟨x, hx⟩, fun _ => rfl⟩

lemma pick_eq_some_iff (f : Site d → ℕ) (x : Site d) :
    pick f = some x ↔ 0 < f x ∧ ∀ y, 0 < f y → code x ≤ code y := by
  classical
  have key : ∀ (h : ∃ x, 0 < f x) (z : Site d), pick f = some z →
      0 < f z ∧ ∀ y, 0 < f y → code z ≤ code y := by
    intro h z hz
    rw [pick, dite_eq_left h] at hz
    obtain ⟨h1, h2⟩ := (Nat.find_spec (exists_code h)).choose_spec
    rw [Option.some.inj hz] at h1 h2
    exact ⟨h2, fun y hy => h1.le.trans (Nat.find_min' (exists_code h) ⟨y, rfl, hy⟩)⟩
  constructor
  · intro hx
    have h : ∃ x, 0 < f x := by
      by_contra h
      rw [pick, dite_eq_right h] at hx
      exact Option.some_ne_none x hx.symm
    exact key h x hx
  · rintro ⟨hx, hmin⟩
    have h : ∃ x, 0 < f x := ⟨x, hx⟩
    obtain ⟨z, hz⟩ : ∃ z, pick f = some z := ⟨_, by rw [pick, dite_eq_left h]⟩
    have hz' := key h z hz
    rw [hz, code_injective (le_antisymm (hz'.2 x hx) (hmin z hz'.1))]

/-! ## Facts on runs -/

/-- The numbers of active particles after the topplings `T`. -/
def act (ω : Env d) (T : List (Site d)) (x : Site d) : ℕ := actives ((runList ω T).1 x)

private lemma run_snoc (ω : Env d) (T : List (Site d)) (y : Site d) :
    runList ω (T ++ [y]) = toppleAt d (stk ω) (runList ω T) y := by
  simp [runList, List.foldl_append]

private lemma run_used (ω : Env d) (T : List (Site d)) :
    (runList ω T).2 = fun x => T.count x := by
  induction T using List.reverseRecOn with
  | nil => rfl
  | append_singleton T y ih =>
    funext x
    rw [run_snoc]
    simp only [toppleAt, ih, Function.update_apply, List.count_append, List.count_singleton,
      beq_iff_eq]
    split_ifs <;> simp_all

private lemma conf_snoc (ω : Env d) (T : List (Site d)) (y : Site d) :
    (runList ω (T ++ [y])).1 = useInstr d y (ω.2 y (T.count y)) (runList ω T).1 := by
  rw [run_snoc]
  simp [toppleAt, stk, run_used]

lemma conf_congr (a a' : Site d → Bool) (ξ : Site d → ℕ → Instr d) (x : Site d)
    (h : x = 0 ∨ a x = a' x) (T : List (Site d)) :
    (runList (a, ξ) T).1 x = (runList (a', ξ) T).1 x := by
  induction T using List.reverseRecOn with
  | nil =>
    change initState a x = initState a' x
    rcases h with rfl | h <;> simp [initState, *]
  | append_singleton T y ih =>
    rw [conf_snoc, conf_snoc]
    change useInstr d y (ξ y (T.count y)) _ x = useInstr d y (ξ y (T.count y)) _ x
    cases ξ y (T.count y) with
    | none =>
      simp only [useInstr, Function.update_apply]
      split_ifs with e
      · subst e; rw [ih]
      · exact ih
    | some p =>
      simp only [useInstr, Function.update_apply]
      split_ifs <;> simp_all

private lemma act_snoc_le (ω : Env d) (T : List (Site d)) (y x : Site d)
    (hx : ∀ p, ω.2 y (T.count y) = some p → nbr y p ≠ x) :
    act ω (T ++ [y]) x ≤ act ω T x := by
  unfold act
  rw [conf_snoc]
  cases h : ω.2 y (T.count y) with
  | none =>
    simp only [useInstr, Function.update_apply]
    split_ifs with e
    · subst e
      generalize (runList ω T).1 x = o
      rcases o with _ | _ | _ | k <;> simp [sleepTry, actives]
    · exact le_rfl
  | some p =>
    have e : x ≠ nbr y p := Ne.symm (hx p h)
    simp only [useInstr, Function.update_apply, ite_eq_right e]
    split_ifs with e'
    · subst e'; simp [actives]
    · exact le_rfl

private lemma act_snoc_target (ω : Env d) (T : List (Site d)) (y : Site d) (p : Fin d × Bool)
    (h : ω.2 y (T.count y) = some p) : 0 < act ω (T ++ [y]) (nbr y p) := by
  unfold act
  rw [conf_snoc, h]
  simp only [useInstr, Function.update_self]
  generalize Function.update (runList ω T).1 y _ (nbr y p) = o
  cases o <;> simp [arrive, actives]

/-- An active site is the origin or was entered by a jump. -/
lemma arrival (ω : Env d) (x : Site d) (T : List (Site d)) (h : 0 < act ω T x) :
    x = 0 ∨ ∃ y j p, j < T.count y ∧ ω.2 y j = some p ∧ nbr y p = x := by
  induction T using List.reverseRecOn with
  | nil =>
    by_cases hx : x = 0
    · exact Or.inl hx
    · change 0 < actives (initState ω.1 x) at h
      simp only [initState, ite_eq_right hx] at h
      split_ifs at h <;> simp [actives] at h
  | append_singleton T z ih =>
    by_cases hx : ∃ p, ω.2 z (T.count z) = some p ∧ nbr z p = x
    · obtain ⟨p, hp, e⟩ := hx
      exact Or.inr ⟨z, T.count z, p, by simp, hp, e⟩
    · have h' : 0 < act ω T x :=
        h.trans_le (act_snoc_le ω T z x fun p hp e => hx ⟨p, hp, e⟩)
      rcases ih h' with h0 | ⟨y, j, p, hj, hp, e⟩
      · exact Or.inl h0
      · exact Or.inr ⟨y, j, p, hj.trans_le (by rw [List.count_append]; omega), hp, e⟩

/-! ## The exploration -/

/-- Add `y` to the found sites. -/
def found (F : List (Site d)) (y : Site d) : List (Site d) := if y ∈ F then F else F ++ [y]

/-- Topple `x`. -/
def push (ω : Env d) (s : List (Site d) × List (Site d)) (x : Site d) :
    List (Site d) × List (Site d) :=
  (s.1 ++ [x], (ω.2 x (s.1.count x)).elim s.2 fun p => found s.2 (nbr x p))

/-- One step: topple the chosen active site, if there is one. -/
noncomputable def step (ω : Env d) (s : List (Site d) × List (Site d)) :
    List (Site d) × List (Site d) :=
  (pick (act ω s.1)).elim s (push ω s)

/-- The toppled sites and the found sites after `t` steps. -/
noncomputable def state (ω : Env d) : ℕ → List (Site d) × List (Site d)
  | 0 => ([], [0])
  | t + 1 => step ω (state ω t)

lemma mem_found (F : List (Site d)) (y z : Site d) : z ∈ found F y ↔ z ∈ F ∨ z = y := by
  unfold found
  split_ifs with h
  · exact ⟨Or.inl, fun h' => h'.elim id fun e => e ▸ h⟩
  · simp

lemma found_eq (F : List (Site d)) (y : Site d) : ∃ e, e.length ≤ 1 ∧ found F y = F ++ e := by
  unfold found
  split_ifs
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[y], by simp, rfl⟩

/-- What holds of every state of the exploration. -/
structure Inv (ω : Env d) (s : List (Site d) × List (Site d)) : Prop where
  legal : Legal ω s.1
  jumps : ∀ y j p, j < s.1.count y → ω.2 y j = some p → nbr y p ∈ s.2
  vis : ∀ y ∈ s.2, y ∈ Visited ω
  nodup : s.2.Nodup
  head : s.2[0]? = some 0
  sub : ∀ y ∈ s.1, y ∈ s.2

lemma Inv.active {ω : Env d} {s} (h : Inv ω s) {x : Site d} (hx : 0 < act ω s.1 x) :
    x ∈ s.2 := by
  rcases arrival ω x s.1 hx with rfl | ⟨y, j, p, hj, hp, e⟩
  · exact List.mem_of_getElem? h.head
  · exact e ▸ h.jumps y j p hj hp

lemma legal_snoc {ω : Env d} {T : List (Site d)} {x : Site d} (hT : Legal ω T)
    (hx : 0 < act ω T x) : Legal ω (T ++ [x]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
  · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
    exact hT k h
  · subst h
    simpa [act] using hx

lemma inv_push {ω : Env d} {s} (h : Inv ω s) {x : Site d} (hx : 0 < act ω s.1 x) :
    Inv ω (push ω s x) := by
  have hsub : ∀ z ∈ s.2, z ∈ (push ω s x).2 := by
    intro z hz
    unfold push
    cases ω.2 x (s.1.count x) with
    | none => exact hz
    | some p => exact (mem_found _ _ _).2 (Or.inl hz)
  have hleg : Legal ω (s.1 ++ [x]) := legal_snoc h.legal hx
  refine ⟨hleg, ?_, ?_, ?_, ?_, ?_⟩
  · intro y j p hj hp
    change j < (s.1 ++ [x]).count y at hj
    by_cases hj' : j < s.1.count y
    · exact hsub _ (h.jumps y j p hj' hp)
    · rw [List.count_append, List.count_singleton] at hj
      by_cases e : x = y
      · subst e
        simp only [beq_self_eq_true, ite_true] at hj
        have : j = s.1.count x := by omega
        subst this
        simp only [push, hp, Option.elim_some]
        exact (mem_found _ _ _).2 (Or.inr rfl)
      · rw [ite_eq_right (by simpa using e)] at hj
        omega
  · intro y hy
    unfold push at hy
    cases hi : ω.2 x (s.1.count x) with
    | none => rw [hi] at hy; exact h.vis y hy
    | some p =>
      rw [hi] at hy
      rcases (mem_found _ _ _).1 hy with hy | rfl
      · exact h.vis y hy
      · exact ⟨_, hleg, act_snoc_target ω s.1 x p hi⟩
  · unfold push
    cases ω.2 x (s.1.count x) with
    | none => exact h.nodup
    | some p =>
      simp only [Option.elim_some, found]
      split_ifs with hm
      · exact h.nodup
      · exact List.Nodup.append h.nodup (List.nodup_singleton _) (by simpa using hm)
  · have h0 : 0 < s.2.length := (List.getElem?_eq_some_iff.1 h.head).1
    unfold push
    cases ω.2 x (s.1.count x) with
    | none => exact h.head
    | some p =>
      obtain ⟨e, -, he⟩ := found_eq s.2 (nbr x p)
      simp only [Option.elim_some, he, List.getElem?_append_left h0]
      exact h.head
  · intro y hy
    change y ∈ s.1 ++ [x] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hsub _ (h.sub y hy)
    · rw [List.mem_singleton] at hy
      exact hsub _ (hy ▸ h.active hx)

lemma inv_state (ω : Env d) (t : ℕ) : Inv ω (state ω t) := by
  induction t with
  | zero =>
    refine ⟨fun k hk => absurd hk (by simp [state]), fun y j p hj => absurd hj (by simp [state]),
      fun y hy => ?_, by simp [state], rfl, fun y hy => by simp [state] at hy⟩
    obtain rfl : y = 0 := by simpa [state] using hy
    exact ⟨[], fun k hk => absurd hk (by simp), by simp [runList, initState, actives]⟩
  | succ t ih =>
    change Inv ω (step ω (state ω t))
    unfold step
    cases h : pick (act ω (state ω t).1) with
    | none => exact ih
    | some x => exact inv_push ih ((pick_eq_some_iff _ _).1 h).1

lemma state_succ_eq (ω : Env d) (t : ℕ) :
    ∃ e, e.length ≤ 1 ∧ (state ω (t + 1)).2 = (state ω t).2 ++ e := by
  change ∃ e, e.length ≤ 1 ∧ (step ω (state ω t)).2 = (state ω t).2 ++ e
  unfold step
  cases pick (act ω (state ω t).1) with
  | none => exact ⟨[], by simp, by simp⟩
  | some x =>
    simp only [Option.elim_some, push]
    cases ω.2 x ((state ω t).1.count x) with
    | none => exact ⟨[], by simp, by simp⟩
    | some p => exact found_eq _ _

lemma state_prefix (ω : Env d) {s t : ℕ} (h : s ≤ t) : (state ω s).2 <+: (state ω t).2 := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ t _ ih =>
    obtain ⟨e, -, he⟩ := state_succ_eq ω t
    exact ih.trans (he ▸ List.prefix_append _ _)

lemma state_get_mono (ω : Env d) {s t k : ℕ} (h : s ≤ t) (hk : k < (state ω s).2.length) :
    (state ω t).2[k]? = (state ω s).2[k]? := by
  obtain ⟨e, he⟩ := state_prefix ω h
  rw [← he, List.getElem?_append_left hk]

end Explore

end ArwThreshold
