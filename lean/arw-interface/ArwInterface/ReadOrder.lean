/-
The model read as an exploration of the instructions.

The exploration has a state: the state of the run and the number of jumps read at each site. It
first makes the topplings of the run (an addition reads nothing), then reads on in the list of each
site until the wanted number of jumps is reached, and then reads positions outside the interval.
Its next position is a function of the state, and the next state is a function of the state and of
the letter read there.
-/
import ArwInterface.WalkLaw

open MeasureTheory LatticeProb ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

namespace Read

lemma pt_mem_dom (n j : ℕ) : pt j ∈ dom n ↔ j ∈ Finset.Icc 1 n := by
  unfold dom ArwHyper.seg
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z, hz, h⟩
    have h0 : z = (j : ℤ) := congrFun h 0
    rw [Finset.mem_Ico] at hz
    rw [Finset.mem_Icc]
    omega
  · intro h
    rw [Finset.mem_Icc] at h
    refine ⟨(j : ℤ), ?_, rfl⟩
    rw [Finset.mem_Ico]
    omega

lemma exists_pt_of_mem_dom {n : ℕ} {x : Site 1} (h : x ∈ dom n) :
    ∃ j ∈ Finset.Icc 1 n, x = pt j := by
  unfold dom ArwHyper.seg at h
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 h
  rw [Finset.mem_Ico] at hz
  refine ⟨z.toNat, Finset.mem_Icc.2 (by omega), funext fun _ => ?_⟩
  change z = ((z.toNat : ℕ) : ℤ)
  omega

lemma pt_zero_notMem (n : ℕ) : pt 0 ∉ dom n := by
  rw [pt_mem_dom, Finset.mem_Icc]
  omega

/-- The sites of the interval, from left to right. -/
def sites (n : ℕ) : List (Site 1) := (List.range n).map fun k => pt (k + 1)

lemma mem_sites {n : ℕ} {x : Site 1} : x ∈ sites n ↔ x ∈ dom n := by
  unfold sites
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact (pt_mem_dom n _).2 (Finset.mem_Icc.2 (by omega))
  · intro h
    obtain ⟨j, hj, rfl⟩ := exists_pt_of_mem_dom h
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, List.mem_range.2 (by omega), by rw [Nat.sub_add_cancel hj.1]⟩

/-- The state of the exploration: the state of the run, and the jumps read at each site. -/
structure St where
  s : State
  jc : Site 1 → ℕ

variable (n : ℕ) (ξ : dom n → Bool) (X : Fin n → dom n) (q : ℕ → ℕ)

/-- The next addition, if the configuration is stable and an addition is left. -/
def advance (s : State) : State :=
  if firstActive n s.1 = none then
    if h : s.2.2 < n then
      (Function.update s.1 (X ⟨s.2.2, h⟩) (arrive (s.1 (X ⟨s.2.2, h⟩))), s.2.1, s.2.2 + 1)
    else s
  else s

/-- The leftmost site whose list has not given enough jumps. -/
def pick (σ : St) : Option (Site 1) :=
  (sites n).find? fun x => decide (σ.jc x < q (x 0).toNat)

/-- The phase: `0` toppling, `1` reading on, `2` nothing left. -/
def ph (σ : St) : Fin 3 :=
  if firstActive n (advance n X σ.s).1 = none then
    if pick n q σ = none then 2 else 1
  else 0

/-- The position read at the step `t` in the state `σ`. -/
def readAt (t : ℕ) (σ : St) : Coord :=
  match firstActive n (advance n X σ.s).1 with
  | some x => (x, σ.s.2.1 x)
  | none =>
    match pick n q σ with
    | some j => (j, σ.s.2.1 j)
    | none => (pt 0, t)

/-- Count the letter `e` read at `x`. -/
def bump (x : Site 1) (e : Instr 1) (jc : Site 1 → ℕ) : Site 1 → ℕ :=
  if e = none then jc else Function.update jc x (jc x + 1)

/-- The state after the letter `e` has been read. -/
def next (e : Instr 1) (σ : St) : St :=
  match firstActive n (advance n X σ.s).1 with
  | some x =>
    ⟨(useInstr 1 x e (advance n X σ.s).1, Function.update σ.s.2.1 x (σ.s.2.1 x + 1),
      (advance n X σ.s).2.2), bump x e σ.jc⟩
  | none =>
    match pick n q σ with
    | some j =>
      ⟨(σ.s.1, Function.update σ.s.2.1 j (σ.s.2.1 j + 1), σ.s.2.2), bump j e σ.jc⟩
    | none => σ

/-- The state after the letters of `l`. -/
def stW (l : List (Instr 1)) : St :=
  l.foldl (fun σ e => next n X q e σ) ⟨startState n ξ, fun _ => 0⟩

/-- The letters read in the first `t` steps. -/
def word (ω : Coord → Instr 1) : ℕ → List (Instr 1)
  | 0 => []
  | t + 1 => word ω t ++ [ω (readAt n X q t (stW n ξ X q (word ω t)))]

/-- The state after `t` steps. -/
def st (ω : Coord → Instr 1) (t : ℕ) : St := stW n ξ X q (word n ξ X q ω t)

/-- The position read at the step `t`. -/
def idx (t : ℕ) (ω : Coord → Instr 1) : Coord := readAt n X q t (st n ξ X q ω t)

/-- The phase of the step `t`. -/
def phase (t : ℕ) (ω : Coord → Instr 1) : Fin 3 := ph n X q (st n ξ X q ω t)

lemma st_zero (ω : Coord → Instr 1) : st n ξ X q ω 0 = ⟨startState n ξ, fun _ => 0⟩ := rfl

lemma st_succ (ω : Coord → Instr 1) (t : ℕ) :
    st n ξ X q ω (t + 1) = next n X q (ω (idx n ξ X q t ω)) (st n ξ X q ω t) := by
  simp only [st, idx, word, stW, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ### Predictability and measurability -/

lemma st_congr (t : ℕ) (ω ω' : Coord → Instr 1)
    (h : ∀ s < t, idx n ξ X q s ω = idx n ξ X q s ω' ∧
      ω (idx n ξ X q s ω) = ω' (idx n ξ X q s ω)) :
    st n ξ X q ω t = st n ξ X q ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    obtain ⟨h2, h3⟩ := h t (Nat.lt_succ_self t)
    rw [st_succ, st_succ, ← h1, ← h2, h3]

lemma measurableSet_word (t : ℕ) (l : List (Instr 1)) :
    MeasurableSet {ω : Coord → Instr 1 | word n ξ X q ω t = l} := by
  induction t generalizing l with
  | zero => exact MeasurableSet.const ([] = l)
  | succ t ih =>
    have h : {ω : Coord → Instr 1 | word n ξ X q ω (t + 1) = l}
        = ⋃ l' : List (Instr 1), {ω | word n ξ X q ω t = l'} ∩
            (fun ω : Coord → Instr 1 => ω (readAt n X q t (stW n ξ X q l'))) ⁻¹'
              {e | l' ++ [e] = l} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, word]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨l', h1, h2⟩ => by rw [h1]; exact h2⟩
    rw [h]
    exact MeasurableSet.iUnion fun l' =>
      (ih l').inter (measurable_pi_apply _ MeasurableSet.of_discrete)

lemma measurable_of_word {β : Type*} [MeasurableSpace β] (t : ℕ) (f : List (Instr 1) → β) :
    Measurable fun ω : Coord → Instr 1 => f (word n ξ X q ω t) := by
  intro A _
  have h : (fun ω : Coord → Instr 1 => f (word n ξ X q ω t)) ⁻¹' A
      = ⋃ l ∈ {l | f l ∈ A}, {ω | word n ξ X q ω t = l} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun l _ => measurableSet_word n ξ X q t l

/-! ### One step -/

lemma firstActive_mem {η : Site 1 → Option ℕ} {x : Site 1} (h : firstActive n η = some x) :
    x ∈ dom n :=
  mem_sites.1 (List.mem_of_find?_eq_some h)

lemma pick_some {σ : St} {j : Site 1} (h : pick n q σ = some j) :
    j ∈ dom n ∧ σ.jc j < q (j 0).toNat :=
  ⟨mem_sites.1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

lemma pick_none {σ : St} (h : pick n q σ = none) {x : Site 1} (hx : x ∈ dom n) :
    q (x 0).toNat ≤ σ.jc x := by
  have := List.find?_eq_none.1 h x (mem_sites.2 hx)
  simpa using this

lemma advance_used (s : State) : (advance n X s).2.1 = s.2.1 := by
  unfold advance
  split_ifs <;> rfl

/-- No toppling is left only if no particle is active and no addition is left. -/
lemma of_advance_none {s : State} (h : firstActive n (advance n X s).1 = none) :
    firstActive n s.1 = none ∧ ¬ s.2.2 < n := by
  by_cases h1 : firstActive n s.1 = none
  swap
  · rw [advance, ite_eq_right h1] at h
    exact absurd h h1
  refine ⟨h1, fun h2 => ?_⟩
  rw [advance, ite_eq_left h1, dite_eq_left h2] at h
  have hx : (X ⟨s.2.2, h2⟩ : Site 1) ∈ sites n := mem_sites.2 (X ⟨s.2.2, h2⟩).2
  refine List.find?_eq_none.1 h _ hx ?_
  rw [decide_eq_true_iff]
  change 0 < actives (Function.update s.1 (X ⟨s.2.2, h2⟩ : Site 1)
    (arrive (s.1 (X ⟨s.2.2, h2⟩))) (X ⟨s.2.2, h2⟩))
  rw [Function.update_self]
  cases s.1 (X ⟨s.2.2, h2⟩) <;> simp [arrive, actives]

lemma advance_of_full {s : State} (h : ¬ s.2.2 < n) : advance n X s = s := by
  unfold advance
  rw [dite_eq_right h, ite_self]

variable {n X q}

lemma ph_eq_zero_iff {σ : St} :
    ph n X q σ = 0 ↔ firstActive n (advance n X σ.s).1 ≠ none := by
  unfold ph
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h1 h⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h1 h⟩
  · exact ⟨fun _ => h1, fun _ => rfl⟩

lemma ph_eq_two_iff {σ : St} :
    ph n X q σ = 2 ↔ firstActive n (advance n X σ.s).1 = none ∧ pick n q σ = none := by
  unfold ph
  split_ifs with h1 h2
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h2⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 h1⟩

/-- In the phases `0` and `1` the next letter of the list of a site of the interval is read. -/
lemma step_read (t : ℕ) (e : Instr 1) {σ : St} (h : ph n X q σ ≠ 2) :
    ∃ x ∈ dom n, readAt n X q t σ = (x, σ.s.2.1 x) ∧
      (next n X q e σ).s.2.1 = Function.update σ.s.2.1 x (σ.s.2.1 x + 1) ∧
      (next n X q e σ).jc = bump x e σ.jc ∧
      (ph n X q σ = 1 → σ.jc x < q (x 0).toNat) := by
  unfold readAt next
  cases h1 : firstActive n (advance n X σ.s).1 with
  | some x =>
    refine ⟨x, firstActive_mem n h1, rfl, rfl, rfl, fun h2 => ?_⟩
    have h0 : ph n X q σ = 0 := ph_eq_zero_iff.2 (by simp [h1])
    exact absurd (h0.symm.trans h2) (by decide)
  | none =>
    cases h2 : pick n q σ with
    | some j =>
      obtain ⟨hj, hjc⟩ := pick_some n q h2
      exact ⟨j, hj, rfl, rfl, rfl, fun _ => hjc⟩
    | none => exact absurd (ph_eq_two_iff.2 ⟨h1, h2⟩) h

lemma step_done (t : ℕ) (e : Instr 1) {σ : St} (h : ph n X q σ = 2) :
    readAt n X q t σ = (pt 0, t) ∧ next n X q e σ = σ := by
  obtain ⟨h1, h2⟩ := ph_eq_two_iff.1 h
  unfold readAt next
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

lemma ph_le_next (e : Instr 1) (σ : St) : ph n X q σ ≤ ph n X q (next n X q e σ) := by
  by_cases h0 : ph n X q σ = 0
  · rw [h0]
    exact Fin.zero_le _
  by_cases h2 : ph n X q σ = 2
  · rw [(step_done 0 e h2).2]
  have h1 : firstActive n (advance n X σ.s).1 = none := by
    by_contra h
    exact h0 (ph_eq_zero_iff.2 h)
  obtain ⟨hs, hfull⟩ := of_advance_none n X h1
  have hn : (next n X q e σ).s.1 = σ.s.1 ∧ (next n X q e σ).s.2.2 = σ.s.2.2 := by
    unfold next
    rw [h1]
    cases pick n q σ <;> exact ⟨rfl, rfl⟩
  have h1' : firstActive n (advance n X (next n X q e σ).s).1 = none := by
    rw [advance_of_full n X (by rw [hn.2]; exact hfull), hn.1]
    exact hs
  have h3 : ph n X q (next n X q e σ) ≠ 0 := fun h => ph_eq_zero_iff.1 h h1'
  have h4 : ph n X q σ = 1 := by omega
  omega

/-! ### All steps -/

variable (n X q)

lemma phase_monotone (ω : Coord → Instr 1) : Monotone fun t => phase n ξ X q t ω := by
  refine monotone_nat_of_le_succ fun t => ?_
  unfold phase
  rw [st_succ]
  exact ph_le_next _ _

/-- The number of letters read at `x` in the first `t` steps. -/
abbrev used (ω : Coord → Instr 1) (t : ℕ) (x : Site 1) : ℕ := (st n ξ X q ω t).s.2.1 x

/-- One step of the whole exploration, when it reads in the interval. -/
lemma read_step (ω : Coord → Instr 1) (t : ℕ) (h : phase n ξ X q t ω ≠ 2) :
    ∃ x ∈ dom n, idx n ξ X q t ω = (x, used n ξ X q ω t x) ∧
      used n ξ X q ω (t + 1) = Function.update (used n ξ X q ω t) x (used n ξ X q ω t x + 1) ∧
      (st n ξ X q ω (t + 1)).jc = bump x (ω (idx n ξ X q t ω)) (st n ξ X q ω t).jc ∧
      (phase n ξ X q t ω = 1 → (st n ξ X q ω t).jc x < q (x 0).toNat) := by
  obtain ⟨x, hx, h1, h2, h3, h4⟩ :=
    step_read (n := n) (X := X) (q := q) t (ω (idx n ξ X q t ω)) (σ := st n ξ X q ω t) h
  refine ⟨x, hx, h1, ?_, ?_, h4⟩
  · unfold used
    rw [st_succ]
    exact h2
  · rw [st_succ]
    exact h3

lemma used_succ_of_two (ω : Coord → Instr 1) (t : ℕ) (h : phase n ξ X q t ω = 2) :
    st n ξ X q ω (t + 1) = st n ξ X q ω t := by
  rw [st_succ]
  exact (step_done t _ h).2

lemma used_monotone (ω : Coord → Instr 1) (x : Site 1) :
    Monotone fun t => used n ξ X q ω t x := by
  refine monotone_nat_of_le_succ fun t => ?_
  by_cases h : phase n ξ X q t ω = 2
  · unfold used
    rw [used_succ_of_two n ξ X q ω t h]
  · obtain ⟨y, _, _, hu, _⟩ := read_step n ξ X q ω t h
    change used n ξ X q ω t x ≤ used n ξ X q ω (t + 1) x
    rw [hu, Function.update_apply]
    split_ifs with hxy
    · subst hxy
      omega
    · exact le_rfl

lemma read_lt (ω : Coord → Instr 1) (t : ℕ) (h : phase n ξ X q t ω ≠ 2) :
    (idx n ξ X q t ω).1 ∈ dom n ∧
      (idx n ξ X q t ω).2 < used n ξ X q ω (t + 1) (idx n ξ X q t ω).1 := by
  obtain ⟨x, hx, h1, hu, _⟩ := read_step n ξ X q ω t h
  rw [h1, hu]
  exact ⟨hx, by simp⟩

/-- Each list is read in its order. -/
lemma exists_read (ω : Coord → Instr 1) (t : ℕ) (x : Site 1) :
    ∀ k < used n ξ X q ω t x, ∃ s < t, idx n ξ X q s ω = (x, k) := by
  induction t with
  | zero =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ t ih =>
    intro k hk
    have old : k < used n ξ X q ω t x → ∃ s < t + 1, idx n ξ X q s ω = (x, k) := fun h => by
      obtain ⟨s, hs, h'⟩ := ih k h
      exact ⟨s, Nat.lt_succ_of_lt hs, h'⟩
    by_cases h : phase n ξ X q t ω = 2
    · refine old ?_
      unfold used at hk ⊢
      rwa [used_succ_of_two n ξ X q ω t h] at hk
    obtain ⟨y, _, h1, hu, _⟩ := read_step n ξ X q ω t h
    rw [hu, Function.update_apply] at hk
    split_ifs at hk with hxy
    · subst hxy
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
      · exact old hk'
      · exact ⟨t, Nat.lt_succ_self t, by rw [h1, hk']⟩
    · exact old hk

lemma idx_fresh (ω : Coord → Instr 1) (t : ℕ) :
    ∀ k < t, idx n ξ X q k ω ≠ idx n ξ X q t ω := by
  intro k hk hkt
  by_cases ht : phase n ξ X q t ω = 2
  · have h1 : idx n ξ X q t ω = (pt 0, t) := (step_done t (ω (0 : Coord)) ht).1
    by_cases hk2 : phase n ξ X q k ω = 2
    · have h2 : idx n ξ X q k ω = (pt 0, k) := (step_done k (ω (0 : Coord)) hk2).1
      rw [h1, h2, Prod.mk.injEq] at hkt
      omega
    · have h2 := (read_lt n ξ X q ω k hk2).1
      rw [hkt, h1] at h2
      exact pt_zero_notMem n h2
  have hk2 : phase n ξ X q k ω ≠ 2 := by
    intro h
    have h' : phase n ξ X q k ω ≤ phase n ξ X q t ω := phase_monotone n ξ X q ω hk.le
    omega
  obtain ⟨x, _, h1, _⟩ := read_step n ξ X q ω t ht
  have h2 := (read_lt n ξ X q ω k hk2).2
  rw [hkt, h1] at h2
  exact absurd (h2.trans_le (used_monotone n ξ X q ω x (Nat.succ_le_of_lt hk))) (lt_irrefl _)

/-- The jumps counted are the jumps among the letters read. -/
lemma jc_eq (ω : Coord → Instr 1) (t : ℕ) (x : Site 1) :
    (st n ξ X q ω t).jc x
      = jumpsOut 1 (0, Function.curry ω) x (used n ξ X q ω t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : phase n ξ X q t ω = 2
    · unfold used at ih ⊢
      rwa [used_succ_of_two n ξ X q ω t h]
    obtain ⟨y, _, h1, hu, hj, _⟩ := read_step n ξ X q ω t h
    rw [hj, hu, h1]
    unfold bump
    have hsucc : ∀ m, jumpsOut 1 (0, Function.curry ω) y (m + 1)
        = jumpsOut 1 (0, Function.curry ω) y m + if ω (y, m) = none then 0 else 1 := by
      intro m
      unfold jumpsOut
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases he : ω (y, m) = none
      · rw [ite_eq_right (by simpa [Function.curry] using he), ite_eq_left he, add_zero]
      · rw [ite_eq_left (by simpa [Function.curry] using he), ite_eq_right he,
          Finset.card_insert_of_notMem
            fun h => Finset.notMem_range_self (Finset.mem_of_mem_filter _ h)]
    by_cases hxy : x = y
    · subst hxy
      split_ifs with he
      · rw [Function.update_self, hsucc, ite_eq_left he, add_zero, ih]
      · rw [Function.update_self, Function.update_self, hsucc, ite_eq_right he, ih]
    · split_ifs with he
      · rw [Function.update_of_ne hxy, ih]
      · rw [Function.update_of_ne hxy, Function.update_of_ne hxy, ih]

/-! ### The run and the phase `0` -/

/-- While the exploration topples, it is in a state of the run. -/
lemma exists_run (ω : Coord → Instr 1) (t : ℕ) (h : ∀ s < t, phase n ξ X q s ω = 0) :
    ∃ m, t ≤ m ∧ (st n ξ X q ω t).s = run n (ξ, X, Function.curry ω) m := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨m, hm, hs⟩ := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    have h0 := ph_eq_zero_iff.1 (h t (Nat.lt_succ_self t))
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h0
    have hrun : ∀ k, run n (ξ, X, Function.curry ω) (k + 1)
        = step n (ξ, X, Function.curry ω) (run n (ξ, X, Function.curry ω) k) := fun k =>
      Function.iterate_succ_apply' _ _ _
    have hadv : ∃ m', m ≤ m' ∧
        advance n X (st n ξ X q ω t).s = run n (ξ, X, Function.curry ω) m' := by
      by_cases h1 : firstActive n (st n ξ X q ω t).s.1 = none
      · refine ⟨m + 1, Nat.le_succ m, ?_⟩
        rw [hrun, ← hs, advance, ite_eq_left h1, step, h1]
      · exact ⟨m, le_rfl, by rw [advance, ite_eq_right h1, hs]⟩
    obtain ⟨m', hm', ha⟩ := hadv
    refine ⟨m' + 1, by omega, ?_⟩
    have hidx : idx n ξ X q t ω = (x, (st n ξ X q ω t).s.2.1 x) := by
      unfold idx readAt
      rw [hx]
    rw [hrun, ← ha, st_succ, hidx]
    unfold step
    rw [hx]
    unfold next
    rw [hx]
    simp only [toppleAt, advance_used, Function.curry]

lemma run_added (ω : Sample n) (t : ℕ) : (run n ω t).2.2 ≤ n := by
  induction t with
  | zero => exact Nat.zero_le n
  | succ t ih =>
    unfold run at ih ⊢
    rw [Function.iterate_succ_apply']
    unfold step
    split
    · exact ih
    · split_ifs with h
      · exact h
      · exact ih

lemma run_of_done (ω : Sample n) {a b : ℕ} (h : Done n (run n ω a)) (hab : a ≤ b) :
    run n ω b = run n ω a := by
  have hfix : step n ω (run n ω a) = run n ω a := by
    unfold step
    rw [h.1]
    exact dite_eq_right (by rw [h.2]; omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  unfold run at hfix ⊢
  rw [add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed hfix d

/-- The toppling phase ends in the final state of the run. -/
lemma exists_final (ω : Coord → Instr 1)
    (hT : ∃ t, Done n (run n (ξ, X, Function.curry ω) t)) :
    ∃ T, (∀ s < T, phase n ξ X q s ω = 0) ∧ phase n ξ X q T ω ≠ 0 ∧
      used n ξ X q ω T = (final n (ξ, X, Function.curry ω)).2.1 := by
  classical
  have hex : ∃ T, phase n ξ X q T ω ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨N, hN⟩ := hT
    obtain ⟨m, hm, hs⟩ := exists_run n ξ X q ω N fun s _ => h s
    rw [run_of_done n _ hN hm] at hs
    refine ph_eq_zero_iff.1 (h N) ?_
    rw [advance_of_full n X (by rw [hs, hN.2]; omega), hs]
    exact hN.1
  refine ⟨Nat.find hex, fun s hs => not_not.1 (Nat.find_min hex hs), Nat.find_spec hex, ?_⟩
  obtain ⟨m, _, hs⟩ := exists_run n ξ X q ω (Nat.find hex) fun s hs =>
    not_not.1 (Nat.find_min hex hs)
  have h1 : firstActive n (advance n X (st n ξ X q ω (Nat.find hex)).s).1 = none := by
    by_contra h
    exact Nat.find_spec hex (ph_eq_zero_iff.2 h)
  obtain ⟨h2, h3⟩ := of_advance_none n X h1
  rw [hs] at h2 h3
  have hdone : Done n (run n (ξ, X, Function.curry ω) m) :=
    ⟨h2, le_antisymm (run_added n _ m) (not_lt.1 h3)⟩
  have hfin : final n (ξ, X, Function.curry ω) = run n (ξ, X, Function.curry ω) m := by
    have he : ∃ t, Done n (run n (ξ, X, Function.curry ω) t) := ⟨m, hdone⟩
    unfold final
    rw [dite_eq_left he]
    exact (run_of_done n _ (Nat.find_spec he) (Nat.find_min' he hdone)).symm
  unfold used
  rw [hfin, hs]

/-! ### The end of the phase `1` -/

lemma exists_jumps (ω : Coord → Instr 1) (x : Site 1) (hJ : {t | ω (x, t) ≠ none}.Infinite)
    (N : ℕ) : ∃ K, N ≤ jumpsOut 1 (0, Function.curry ω) x K := by
  obtain ⟨F, hF, hcard⟩ := hJ.exists_subset_card_eq N
  refine ⟨F.sup id + 1, hcard ▸ Finset.card_le_card fun k hk => ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hk), hF hk⟩

lemma jumpsOut_mono (ω : Coord → Instr 1) (x : Site 1) {a b : ℕ} (h : a ≤ b) :
    jumpsOut 1 (0, Function.curry ω) x a ≤ jumpsOut 1 (0, Function.curry ω) x b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma le_sum_used (ω : Coord → Instr 1) (t : ℕ) (h : ∀ s < t, phase n ξ X q s ω ≠ 2) :
    t ≤ ∑ x ∈ dom n, used n ξ X q ω t x := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have h1 := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    obtain ⟨y, hy, _, hu, _⟩ := read_step n ξ X q ω t (h t (Nat.lt_succ_self t))
    refine Nat.succ_le_of_lt (h1.trans_lt (Finset.sum_lt_sum (fun x _ => ?_) ⟨y, hy, ?_⟩))
    · exact used_monotone n ξ X q ω x (Nat.le_succ t)
    · rw [hu, Function.update_self]
      omega

lemma exists_two (ω : Coord → Instr 1) (hJ : ∀ x : Site 1, {t | ω (x, t) ≠ none}.Infinite)
    (hT : ∃ t, Done n (run n (ξ, X, Function.curry ω) t)) :
    ∃ T, phase n ξ X q T ω = 2 := by
  obtain ⟨T, _, hT1, _⟩ := exists_final n ξ X q ω hT
  choose K hK using fun x : Site 1 => exists_jumps ω x (hJ x) (q (x 0).toNat)
  by_contra hne
  push Not at hne
  have bound : ∀ t x, used n ξ X q ω t x ≤ max (used n ξ X q ω T x) (K x) := by
    intro t x
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      by_cases htT : t < T
      · exact (used_monotone n ξ X q ω x (Nat.succ_le_of_lt htT)).trans (le_max_left _ _)
      obtain ⟨y, _, _, hu, _, hq⟩ := read_step n ξ X q ω t (hne t)
      have h1 : phase n ξ X q t ω = 1 := by
        have h' : phase n ξ X q T ω ≤ phase n ξ X q t ω :=
          phase_monotone n ξ X q ω (not_lt.1 htT)
        have h2 := hne t
        omega
      rw [hu, Function.update_apply]
      split_ifs with hxy
      · subst hxy
        refine le_max_of_le_right (Nat.succ_le_of_lt ?_)
        by_contra hc
        have h2 := jumpsOut_mono ω x (not_lt.1 hc)
        rw [← jc_eq n ξ X q ω t x] at h2
        exact absurd (hq h1) (not_lt.2 ((hK x).trans h2))
      · exact ih
  have h1 := le_sum_used n ξ X q ω (∑ x ∈ dom n, max (used n ξ X q ω T x) (K x) + 1)
    fun s _ => hne s
  have h2 := h1.trans (Finset.sum_le_sum (s := dom n) fun x _ => bound _ x)
  omega

/-! ### What the phases read -/

/-- The two statements on the positions read, for one array of letters. -/
lemma reads (ω : Coord → Instr 1) (hJ : ∀ x : Site 1, {t | ω (x, t) ≠ none}.Infinite)
    (hT : ∃ t, Done n (run n (ξ, X, Function.curry ω) t)) :
    (∀ c : Coord, (∃ t, phase n ξ X q t ω = 0 ∧ idx n ξ X q t ω = c) ↔
      c.1 ∈ dom n ∧ c.2 < (final n (ξ, X, Function.curry ω)).2.1 c.1) ∧
    (∀ c : Coord, (∃ t, phase n ξ X q t ω ≠ 2 ∧ idx n ξ X q t ω = c) ↔
      c.1 ∈ dom n ∧ (c.2 < (final n (ξ, X, Function.curry ω)).2.1 c.1 ∨
        jumpsOut 1 (0, Function.curry ω) c.1 c.2 < q (c.1 0).toNat)) := by
  classical
  obtain ⟨T, hT0, hT1, hfin⟩ := exists_final n ξ X q ω hT
  have mono := phase_monotone n ξ X q ω
  have lt_T : ∀ t, phase n ξ X q t ω = 0 → t < T := by
    intro t ht
    by_contra hc
    have h' : phase n ξ X q T ω ≤ phase n ξ X q t ω := mono (not_lt.1 hc)
    omega
  have hex := exists_two n ξ X q ω hJ hT
  set T2 := Nat.find hex with hT2
  have h2 : phase n ξ X q T2 ω = 2 := Nat.find_spec hex
  have lt_T2 : ∀ t, phase n ξ X q t ω ≠ 2 ↔ t < T2 := by
    intro t
    refine ⟨fun ht => ?_, fun ht => Nat.find_min hex ht⟩
    by_contra hc
    have h' : phase n ξ X q T2 ω ≤ phase n ξ X q t ω := mono (not_lt.1 hc)
    omega
  have hTT2 : T ≤ T2 := by
    by_contra hc
    have h' := hT0 T2 (not_le.1 hc)
    omega
  have mem_of : ∀ t (c : Coord), c.2 < used n ξ X q ω t c.1 → c.1 ∈ dom n := by
    intro t c hc
    obtain ⟨s, _, hs⟩ := exists_read n ξ X q ω t c.1 c.2 hc
    by_cases h : phase n ξ X q s ω = 2
    · have h1 : idx n ξ X q s ω = (pt 0, s) := (step_done s (ω (0 : Coord)) h).1
      rw [h1] at hs
      have h3 : pt 0 = c.1 := congrArg Prod.fst hs
      have h4 : c.2 < used n ξ X q ω t (pt 0) := h3 ▸ hc
      have h5 : ∀ t, used n ξ X q ω t (pt 0) = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          by_cases h6 : phase n ξ X q t ω = 2
          · unfold used at ih ⊢
            rwa [used_succ_of_two n ξ X q ω t h6]
          obtain ⟨y, hy, _, hu, _⟩ := read_step n ξ X q ω t h6
          rw [hu, Function.update_of_ne fun h7 : pt 0 = y => pt_zero_notMem n (h7 ▸ hy)]
          exact ih
      rw [h5] at h4
      exact absurd h4 (Nat.not_lt_zero _)
    · have h1 := (read_lt n ξ X q ω s h).1
      rwa [hs] at h1
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [← hfin]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h := read_lt n ξ X q ω t (by omega)
      exact ⟨h.1, h.2.trans_le
        (used_monotone n ξ X q ω _ (Nat.succ_le_of_lt (lt_T t ht)))⟩
    · rintro ⟨_, hc⟩
      obtain ⟨s, hs, h⟩ := exists_read n ξ X q ω T c.1 c.2 hc
      exact ⟨s, hT0 s hs, h⟩
  · rw [← hfin]
    have key : (∃ t, phase n ξ X q t ω ≠ 2 ∧ idx n ξ X q t ω = c) ↔
        c.1 ∈ dom n ∧ c.2 < used n ξ X q ω T2 c.1 := by
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h := read_lt n ξ X q ω t ht
        exact ⟨h.1, h.2.trans_le
          (used_monotone n ξ X q ω _ (Nat.succ_le_of_lt ((lt_T2 t).1 ht)))⟩
      · rintro ⟨_, hc⟩
        obtain ⟨s, hs, h⟩ := exists_read n ξ X q ω T2 c.1 c.2 hc
        exact ⟨s, (lt_T2 s).2 hs, h⟩
    rw [key]
    refine and_congr_right fun hc => ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hu : c.2 < used n ξ X q ω T c.1
      · exact Or.inl hu
      right
      obtain ⟨s, hs, hsc⟩ := exists_read n ξ X q ω T2 c.1 c.2 h
      have hs2 := (lt_T2 s).2 hs
      have hsT : T ≤ s := by
        by_contra hlt
        have h' := (read_lt n ξ X q ω s hs2).2
        rw [hsc] at h'
        exact hu (h'.trans_le (used_monotone n ξ X q ω _ (Nat.succ_le_of_lt (not_le.1 hlt))))
      have h1 : phase n ξ X q s ω = 1 := by
        have h' : phase n ξ X q T ω ≤ phase n ξ X q s ω := mono hsT
        omega
      obtain ⟨y, _, h3, _, _, hq⟩ := read_step n ξ X q ω s hs2
      have h4 := h3.symm.trans hsc
      have hy : y = c.1 := congrArg Prod.fst h4
      have hk : used n ξ X q ω s y = c.2 := congrArg Prod.snd h4
      have h5 := hq h1
      rw [jc_eq n ξ X q ω s y, hk, hy] at h5
      exact h5
    · rcases h with h | h
      · exact h.trans_le (used_monotone n ξ X q ω _ hTT2)
      by_contra hlt
      have h3 := pick_none n q (ph_eq_two_iff.1 h2).2 hc
      rw [jc_eq n ξ X q ω T2 c.1] at h3
      exact absurd h (not_lt.2 (h3.trans (jumpsOut_mono ω c.1 (not_lt.1 hlt))))

end Read

/-- Almost every array of letters has infinitely many jumps in each list and gives a run which
ends. -/
lemma ae_coord_good (hD : WalkDom) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (ξ : dom n → Bool)
    (X : Fin n → dom n) :
    ∀ᵐ ω ∂coordLaw lam, (∀ x : Site 1, {t | ω (x, t) ≠ none}.Infinite) ∧
      ∃ t, Done n (run n (ξ, X, Function.curry ω) t) := by
  have hmp := uncurryLaw_holds lam hlam
  have hcur : Measurable fun c : Coord → Instr 1 => Function.curry c :=
    Measurable.of_eval fun x => Measurable.of_eval fun k => measurable_pi_apply (x, k)
  have hmap : (coordLaw lam).map (fun c => Function.curry c) = insLaw lam := by
    rw [← hmp.map_eq, Measure.map_map hcur hmp.measurable]
    exact Measure.map_id
  have hins : ∀ᵐ ins ∂insLaw lam, (∀ x : Site 1, {t | ins x t ≠ none}.Infinite) ∧
      ∃ t, Done n (run n (ξ, X, ins) t) := by
    filter_upwards [infiniteJumps_holds lam hlam, (walkLaw_holds lam hlam n ξ X).1] with ins h1 h2
    exact ⟨h1, (hD n (ξ, X, ins) h1 h2).1⟩
  rw [← hmap] at hins
  exact ae_of_ae_map hcur.aemeasurable hins

/-- **The model as an exploration**, from the domination of the run by the walks. -/
theorem readOrder_of_walkDom (hD : WalkDom) : ReadOrder := by
  intro n lam hlam ξ X q
  have hro : ReadsOnlyRevealed (X := fun _ => Instr 1) (Read.idx n ξ X q) := by
    intro t ω ω' h
    unfold Read.idx
    rw [Read.st_congr n ξ X q t ω ω' h]
  refine ⟨Read.idx n ξ X q, Read.phase n ξ X q, ⟨?_, ?_, ?_⟩, hro, ?_, ?_,
    Read.phase_monotone n ξ X q, ?_, ?_⟩
  · intro t
    exact Read.measurable_of_word n ξ X q t
      fun l => Read.readAt n X q t (Read.stW n ξ X q l)
  · exact fun t ω => Read.idx_fresh n ξ X q ω t
  · exact fun t ω j c hj => pred_of_readsOnly hro t ω j c hj
  · intro t
    exact Read.measurable_of_word n ξ X q t fun l => Read.ph n X q (Read.stW n ξ X q l)
  · intro t ω ω' h
    unfold Read.phase
    rw [Read.st_congr n ξ X q t ω ω' h]
  · intro ω t ht k hk
    obtain ⟨x, _, h1, _⟩ := Read.read_step n ξ X q ω t ht
    rw [h1] at hk ⊢
    exact Read.exists_read n ξ X q ω t x k hk
  · filter_upwards [ae_coord_good hD hlam n ξ X] with ω h
    exact Read.reads n ξ X q ω h.1 h.2

end ArwInterface
