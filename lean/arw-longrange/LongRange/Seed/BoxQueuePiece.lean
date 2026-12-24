/-
The boxes in breadth first order: an entrance, once set, is kept, every queued box is processed, and
every box which open boxes reach from box `0` is entered.

Text: line 167.
-/
import LongRange.StageBBox

open ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB.BoxLegal

variable {d : ℕ}

/-- One long jump of box `i`: the box which it names is entered, if it was not before. -/
noncomputable def enter (i : Site d) (s : BoxQueue d) (jb : Site d × Site d) : BoxQueue d :=
  open Classical in
  if s.1 (i + jb.1) = none then
    (Function.update s.1 (i + jb.1) (some jb.2), s.2 ++ [i + jb.1])
  else s

lemma enter_spec (i : Site d) (L : List (Site d × Site d)) (s : BoxQueue d) :
    ∃ new : List (Site d), (L.foldl (enter i) s).2 = s.2 ++ new ∧ new.Nodup ∧
      (∀ j, s.1 j ≠ none → (L.foldl (enter i) s).1 j = s.1 j ∧ j ∉ new) ∧
      (∀ j ∈ new, (L.foldl (enter i) s).1 j ≠ none) ∧
      (∀ j, s.1 j = none → (L.foldl (enter i) s).1 j ≠ none → j ∈ new) ∧
      (∀ j e, (L.foldl (enter i) s).1 j = some e →
        s.1 j = some e ∨ ∃ jb ∈ L, j = i + jb.1 ∧ e = jb.2) ∧
      ∀ jb ∈ L, (L.foldl (enter i) s).1 (i + jb.1) ≠ none := by
  classical
  induction L generalizing s with
  | nil =>
    exact ⟨[], by simp, List.nodup_nil, fun j _ => ⟨rfl, List.not_mem_nil⟩, by simp,
      fun j h h' => absurd h h', fun j e h => Or.inl h, by simp⟩
  | cons a L ih =>
    rw [List.foldl_cons]
    by_cases h : s.1 (i + a.1) = none
    · set s1 : BoxQueue d := (Function.update s.1 (i + a.1) (some a.2), s.2 ++ [i + a.1]) with hs1
      have he : enter i s a = s1 := by rw [enter, ite_eq_left h]
      rw [he]
      obtain ⟨new, h2, hnd, hold, hnew, hfresh, hval, hall⟩ := ih s1
      have hhead : s1.1 (i + a.1) = some a.2 := by simp [hs1]
      have hhead' : s1.1 (i + a.1) ≠ none := by
        rw [hhead]
        exact Option.some_ne_none _
      have hother : ∀ j, j ≠ i + a.1 → s1.1 j = s.1 j := fun j hj => by
        simp [hs1, Function.update_of_ne hj]
      refine ⟨(i + a.1) :: new, by rw [h2]; simp [hs1],
        List.nodup_cons.2 ⟨(hold _ hhead').2, hnd⟩, fun j hj => ?_, fun j hj => ?_,
        fun j hj hj' => ?_, fun j e hj => ?_, fun jb hjb => ?_⟩
      · have hne : j ≠ i + a.1 := fun e => hj (e ▸ h)
        have hj1 : s1.1 j ≠ none := by rwa [hother j hne]
        exact ⟨(hold j hj1).1.trans (hother j hne),
          fun hm => (List.mem_cons.1 hm).elim hne (hold j hj1).2⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · rw [(hold _ hhead').1]
          exact hhead'
        · exact hnew j hj
      · by_cases hne : j = i + a.1
        · exact List.mem_cons.2 (Or.inl hne)
        · exact List.mem_cons_of_mem _ (hfresh j ((hother j hne).trans hj) hj')
      · rcases hval j e hj with h1 | ⟨jb, hjb, h1⟩
        · by_cases hne : j = i + a.1
          · rw [hne, hhead] at h1
            exact Or.inr ⟨a, List.mem_cons_self, hne, (Option.some_injective _ h1).symm⟩
          · exact Or.inl ((hother j hne).symm.trans h1)
        · exact Or.inr ⟨jb, List.mem_cons_of_mem _ hjb, h1⟩
      · rcases List.mem_cons.1 hjb with rfl | hjb
        · rw [(hold _ hhead').1]
          exact hhead'
        · exact hall jb hjb
    · have he : enter i s a = s := by rw [enter, ite_eq_right h]
      rw [he]
      obtain ⟨new, h2, hnd, hold, hnew, hfresh, hval, hall⟩ := ih s
      refine ⟨new, h2, hnd, hold, hnew, hfresh, fun j e hj => ?_, fun jb hjb => ?_⟩
      · exact (hval j e hj).imp_right fun ⟨jb, hjb, h1⟩ => ⟨jb, List.mem_cons_of_mem _ hjb, h1⟩
      · rcases List.mem_cons.1 hjb with rfl | hjb
        · rw [(hold _ h).1]
          exact h
        · exact hall jb hjb

variable (d) (k : ℕ) (α c : ℝ) (ζ : Source d)

/-- The `n`-th long jump of the trial of box `i` entered at `e`. -/
noncomputable def jumpOf (i e : Site d) (n : ℕ) : Site d × Site d :=
  (trial d k α c i e ζ).2.getD n (0, 0)

/-- What processing the first box of the queue does. -/
lemma step_spec (ent : Site d → Option (Site d)) (i : Site d) (q : List (Site d)) :
    let e := (ent i).getD 0
    let s := queueStep d k α c ζ (ent, i :: q)
    ∃ new : List (Site d), s.2 = q ++ new ∧ new.Nodup ∧
      (∀ j, ent j ≠ none → s.1 j = ent j ∧ j ∉ new) ∧
      (∀ j ∈ new, s.1 j ≠ none) ∧
      (∀ j, ent j = none → s.1 j ≠ none → j ∈ new) ∧
      (∀ j e', s.1 j = some e' → ent j = some e' ∨ trialOpen d k α c i e ζ ∧
        ∃ n < seedEmit d k α, j = i + (jumpOf d k α c ζ i e n).1 ∧
          e' = (jumpOf d k α c ζ i e n).2) ∧
      (trialOpen d k α c i e ζ → ∀ n < seedEmit d k α,
        s.1 (i + (jumpOf d k α c ζ i e n).1) ≠ none) := by
  classical
  intro e s
  by_cases h : trialOpen d k α c i e ζ
  · have hs : s = ((List.range (seedEmit d k α)).map (jumpOf d k α c ζ i e)).foldl (enter i)
        (ent, q) := by
      rw [List.foldl_map]
      exact ite_eq_left h
    obtain ⟨new, h2, hnd, hold, hnew, hfresh, hval, hall⟩ :=
      enter_spec i ((List.range (seedEmit d k α)).map (jumpOf d k α c ζ i e)) (ent, q)
    rw [← hs] at h2 hold hnew hfresh hval hall
    refine ⟨new, h2, hnd, hold, hnew, hfresh, fun j e' hj => ?_, fun _ n hn => ?_⟩
    · refine (hval j e' hj).imp_right fun ⟨jb, hjb, h1, h3⟩ => ⟨h, ?_⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hjb
      exact ⟨n, List.mem_range.1 hn, h1, h3⟩
    · exact hall _ (List.mem_map_of_mem (List.mem_range.2 hn))
  · have hs : s = (ent, q) := ite_eq_right h
    rw [hs]
    exact ⟨[], by simp, List.nodup_nil, fun j _ => ⟨rfl, List.not_mem_nil⟩, by simp,
      fun j h1 h2 => absurd h1 h2, fun j e' hj => Or.inl hj, fun h' => absurd h' h⟩

lemma boxQueue_succ (n : ℕ) :
    boxQueue d k α c ζ (n + 1) = queueStep d k α c ζ (boxQueue d k α c ζ n) :=
  Function.iterate_succ_apply' _ _ _

/-- An entrance, once set, is kept. -/
lemma entrance_mono {n m : ℕ} (h : n ≤ m) {i e : Site d}
    (hi : (boxQueue d k α c ζ n).1 i = some e) : (boxQueue d k α c ζ m).1 i = some e := by
  induction m, h using Nat.le_induction with
  | base => exact hi
  | succ m _ ih =>
    rw [boxQueue_succ]
    generalize boxQueue d k α c ζ m = s at ih ⊢
    obtain ⟨ent, _ | ⟨j, q⟩⟩ := s
    · exact ih
    obtain ⟨new, -, -, hold, -⟩ := step_spec d k α c ζ ent j q
    change ent i = some e at ih
    rw [(hold i (by rw [ih]; exact Option.some_ne_none _)).1, ih]

lemma boxEntrance_eq {n : ℕ} {i e : Site d} (hi : (boxQueue d k α c ζ n).1 i = some e) :
    boxEntrance d k α c ζ i = e := by
  classical
  have h : ∃ n, (boxQueue d k α c ζ n).1 i ≠ none :=
    ⟨n, by rw [hi]; exact Option.some_ne_none _⟩
  rw [boxEntrance, dite_eq_left h]
  obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 (Nat.find_spec h)
  have hle : Nat.find h ≤ n := Nat.find_min' h (by rw [hi]; exact Option.some_ne_none _)
  have := entrance_mono d k α c ζ hle he'
  rw [hi] at this
  rw [he', Option.some_injective _ this]
  rfl

/-- A queued box is processed. -/
lemma queued_head (p n : ℕ) {i : Site d} (h : (boxQueue d k α c ζ n).2[p]? = some i) :
    ∃ m, (boxQueue d k α c ζ m).2.head? = some i := by
  induction p generalizing n with
  | zero => exact ⟨n, by rw [List.head?_eq_getElem?]; exact h⟩
  | succ p ih =>
    refine ih (n + 1) ?_
    rw [boxQueue_succ]
    generalize boxQueue d k α c ζ n = s at h ⊢
    obtain ⟨ent, _ | ⟨j, q⟩⟩ := s
    · simp at h
    obtain ⟨new, h2, -⟩ := step_spec d k α c ζ ent j q
    change (j :: q)[p + 1]? = some i at h
    rw [List.getElem?_cons_succ] at h
    obtain ⟨hp, -⟩ := List.getElem?_eq_some_iff.1 h
    rw [h2, List.getElem?_append_left hp, h]

/-- An entered box was queued. -/
lemma entered_queued (n : ℕ) {i : Site d} (h : (boxQueue d k α c ζ n).1 i ≠ none) :
    ∃ m, i ∈ (boxQueue d k α c ζ m).2 := by
  classical
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    change Function.update (fun _ : Site d => (none : Option (Site d))) 0 (some 0) i ≠ none at h
    change i ∈ [(0 : Site d)]
    by_contra hi
    rw [List.mem_singleton] at hi
    rw [Function.update_of_ne hi] at h
    exact h rfl
  | succ n ih =>
    by_cases hn : (boxQueue d k α c ζ n).1 i = none
    swap
    · exact ih hn
    refine ⟨n + 1, ?_⟩
    rw [boxQueue_succ] at h ⊢
    generalize boxQueue d k α c ζ n = s at h hn ⊢
    obtain ⟨ent, _ | ⟨j, q⟩⟩ := s
    · exact absurd hn h
    obtain ⟨new, h2, -, -, -, hfresh, -⟩ := step_spec d k α c ζ ent j q
    rw [h2]
    exact List.mem_append_right _ (hfresh i hn h)

/-- A queued box is entered. -/
lemma queued_entered (n : ℕ) : ∀ i ∈ (boxQueue d k α c ζ n).2,
    (boxQueue d k α c ζ n).1 i ≠ none := by
  classical
  induction n with
  | zero =>
    intro i hi
    change i ∈ [(0 : Site d)] at hi
    rw [List.mem_singleton.1 hi]
    change Function.update (fun _ : Site d => (none : Option (Site d))) 0 (some 0) 0 ≠ none
    rw [Function.update_self]
    exact Option.some_ne_none _
  | succ n ih =>
    rw [boxQueue_succ]
    generalize boxQueue d k α c ζ n = s at ih ⊢
    obtain ⟨ent, _ | ⟨j, q⟩⟩ := s
    · exact ih
    obtain ⟨new, h2, -, hold, hnew, -⟩ := step_spec d k α c ζ ent j q
    intro i hi
    rw [h2] at hi
    rcases List.mem_append.1 hi with hi | hi
    · have := ih i (List.mem_cons_of_mem _ hi)
      rw [(hold i this).1]
      exact this
    · exact hnew i hi

/-- Every box reached through open boxes is entered. -/
lemma reach_entered {i : Site d}
    (h : Relation.ReflTransGen (coarseEdge (seedEmit d k α) (coarseOut d k α c ζ)) 0 i) :
    ∃ n e, (boxQueue d k α c ζ n).1 i = some e := by
  classical
  induction h with
  | refl =>
    refine ⟨0, 0, ?_⟩
    change Function.update (fun _ : Site d => (none : Option (Site d))) 0 (some 0) 0 = some 0
    rw [Function.update_self]
  | @tail j j' _ hedge ih =>
    obtain ⟨n, e, hj⟩ := ih
    obtain ⟨m, hm⟩ := entered_queued d k α c ζ n (i := j) (by rw [hj]; exact Option.some_ne_none _)
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨t, ht⟩ := queued_head d k α c ζ p m hp
    have hjt : (boxQueue d k α c ζ t).1 j = some e := by
      have h1 := entrance_mono d k α c ζ (le_max_left n t) hj
      obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1
        (queued_entered d k α c ζ t j (List.mem_of_head? ht))
      have h2 := entrance_mono d k α c ζ (le_max_right n t) he'
      rw [h1] at h2
      rw [he', Option.some_injective _ h2]
    obtain ⟨hopen, -, a, ha, hstep⟩ := hedge
    have hent := boxEntrance_eq d k α c ζ hj
    have hop : trialOpen d k α c j e ζ := by
      rw [← hent]
      exact of_decide_eq_true hopen
    have hjj : j' = j + (jumpOf d k α c ζ j e a).1 := by
      rw [← hstep]
      change j + trialSteps d k α c j (boxEntrance d k α c ζ j) ζ a = _
      rw [hent, trialSteps, ite_eq_left ⟨hop, ha⟩]
      rfl
    have hne : (boxQueue d k α c ζ (t + 1)).1 j' ≠ none := by
      rw [boxQueue_succ]
      generalize boxQueue d k α c ζ t = s at ht hjt ⊢
      obtain ⟨ent, _ | ⟨x, q⟩⟩ := s
      · simp at ht
      obtain rfl : x = j := by simpa using ht
      obtain ⟨new, -, -, -, -, -, -, hall⟩ := step_spec d k α c ζ ent x q
      change ent x = some e at hjt
      rw [hjt] at hall
      rw [hjj]
      exact hall hop a ha
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hne
    exact ⟨t + 1, e', he'⟩

end ArwLongrange.StageB.BoxLegal
