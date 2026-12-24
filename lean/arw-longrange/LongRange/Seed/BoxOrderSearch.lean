/-
The law of the coarse field (l.162-167). Second part: the boxes processed by the breadth first
search, what they keep, and the measurability of the state of the search.
-/
import LongRange.Seed.BoxOrderMeas
import LongRange.Seed.BoxQueuePiece
import LongRange.Seed.BoxTrialPiece

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB.BoxOrder

open Short.BoxTools

variable {d : ℕ} {k : ℕ} {α c : ℝ}

/-- What the trial of the box `i` with entrance `e` gives to the coarse field. -/
noncomputable def obsBox (d k : ℕ) (α c : ℝ) (i e : Site d) (ζ : Source d) : Bool × (ℕ → Site d) :=
  (open Classical in decide (trialOpen d k α c i e ζ), trialSteps d k α c i e ζ)

lemma meas_obsBox (i e : Site d) : Measurable (obsBox d k α c i e) := by
  classical
  refine Measurable.prodMk (measurable_to_bool ?_) (measurable_pi_iff.2 fun n => ?_)
  · have h : (fun ζ : Source d => decide (trialOpen d k α c i e ζ)) ⁻¹' {true}
        = {ζ | trialOpen d k α c i e ζ} := by
      ext ζ
      simp
    rw [h]
    exact meas_open i e
  · unfold trialSteps
    refine Measurable.ite ((meas_open i e).inter (MeasurableSet.const _)) ?_ ?_
    · exact measurable_to_countable' fun y =>
        (fib_boxTrial i e).comp (fun s => (s.2.getD n (0, 0)).1) y
    · exact (measurable_pi_apply n).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd))

lemma obsBox_same (i e : Site d) (he : e ∈ central d (boxSide d k α)) (ζ ζ' : Source d)
    (h : SameBox d k α i ζ ζ') : obsBox d k α c i e ζ = obsBox d k α c i e ζ' := by
  have ht := trial_same (c := c) i e he ζ ζ' h
  have ho : trialOpen d k α c i e ζ = trialOpen d k α c i e ζ' := by
    unfold trialOpen; rw [ht]
  unfold obsBox trialSteps
  simp only [ht, h.2]
  rw [ho]

/-- The boxes processed in the first `n` steps. -/
noncomputable def popped (d k : ℕ) (α c : ℝ) (ζ : Source d) : ℕ → Finset (Site d)
  | 0 => ∅
  | n + 1 => popped d k α c ζ n ∪ (boxQueue d k α c ζ n).2.head?.toFinset

/-- What holds for the queue, with `D` the boxes processed. -/
structure QueueOk (d M : ℕ) (D : Finset (Site d)) (s : BoxQueue d) : Prop where
  nodup : s.2.Nodup
  queued : ∀ j ∈ s.2, s.1 j ≠ none ∧ j ∉ D
  done : ∀ j ∈ D, s.1 j ≠ none
  cent : ∀ j v, s.1 j = some v → v ∈ central d M

lemma zero_cent (M : ℕ) : (0 : Site d) ∈ central d M := by
  refine Fintype.mem_piFinset.2 fun q => ?_
  simp only [Pi.zero_apply, Finset.mem_Icc]
  omega

lemma head_cent {M : ℕ} {s : BoxQueue d} (h : ∀ j v, s.1 j = some v → v ∈ central d M)
    (i : Site d) : (s.1 i).getD 0 ∈ central d M := by
  cases hv : s.1 i with
  | none => exact zero_cent M
  | some v => exact h i v hv

/-- The jumps of a trial from a central entrance enter their boxes centrally. -/
lemma jump_cent (i e : Site d) (he : e ∈ central d (boxSide d k α)) (ζ : Source d) (n : ℕ) :
    (BoxLegal.jumpOf d k α c ζ i e n).2 ∈ central d (boxSide d k α) := by
  have h : ∀ p ∈ (trial d k α c i e ζ).2, p.2 ∈ central d (boxSide d k α) :=
    fun p hp => ((BoxLegal.trial_inv d k α c i e he ζ (seedL d k α)).2.1 p hp).2
  unfold BoxLegal.jumpOf
  rw [List.getD_eq_getElem?_getD]
  cases hl : (trial d k α c i e ζ).2[n]? with
  | none => exact zero_cent _
  | some p => exact h p (List.mem_of_getElem? hl)

lemma good (ζ : Source d) (n : ℕ) :
    QueueOk d (boxSide d k α) (popped d k α c ζ n) (boxQueue d k α c ζ n) := by
  induction n with
  | zero =>
    have h0 : boxQueue d k α c ζ 0 = (Function.update (fun _ => none) 0 (some 0), [0]) := rfl
    rw [h0]
    refine ⟨List.nodup_singleton _, fun j hj => ?_, fun j hj => ?_, fun j v hv => ?_⟩
    · rw [List.mem_singleton] at hj
      subst hj
      simp [popped]
    · simp [popped] at hj
    · change Function.update (fun _ : Site d => (none : Option (Site d))) 0 (some 0) j
        = some v at hv
      by_cases e : j = 0
      · rw [e, Function.update_self, Option.some.injEq] at hv
        exact hv ▸ zero_cent _
      · rw [Function.update_of_ne e] at hv
        exact absurd hv (by simp)
  | succ n ih =>
    rw [BoxLegal.boxQueue_succ]
    change QueueOk d _ (popped d k α c ζ n ∪ (boxQueue d k α c ζ n).2.head?.toFinset) _
    generalize popped d k α c ζ n = D at ih ⊢
    generalize boxQueue d k α c ζ n = s at ih ⊢
    obtain ⟨ent, q⟩ := s
    cases q with
    | nil =>
      rw [show queueStep d k α c ζ (ent, []) = (ent, []) from rfl]
      simpa using ih
    | cons i q =>
      obtain ⟨new, h2, hnd, hold, hnew, -, hval, -⟩ := BoxLegal.step_spec d k α c ζ ent i q
      have hi := ih.queued i List.mem_cons_self
      have hq := List.nodup_cons.1 ih.nodup
      have hU : D ∪ (i :: q).head?.toFinset = insert i D := by
        rw [List.head?_cons, Option.toFinset_some, Finset.union_comm, ← Finset.insert_eq]
      rw [hU]
      refine ⟨?_, fun j hj => ?_, fun j hj => ?_, fun j v hv => ?_⟩
      · rw [h2]
        exact hq.2.append hnd fun a ha => (hold a (ih.queued a (List.mem_cons_of_mem _ ha)).1).2
      · rw [h2] at hj
        rw [Finset.mem_insert, not_or]
        rcases List.mem_append.1 hj with hj | hj
        · have h1 := ih.queued j (List.mem_cons_of_mem _ hj)
          refine ⟨?_, fun e => hq.1 (e ▸ hj), h1.2⟩
          rw [(hold j h1.1).1]
          exact h1.1
        · have h0 : ent j = none := by
            by_contra h
            exact (hold j h).2 hj
          exact ⟨hnew j hj, fun e => hi.1 (e ▸ h0), fun h => ih.done j h h0⟩
      · have h0 : ent j ≠ none := by
          rcases Finset.mem_insert.1 hj with e | hj
          · exact e ▸ hi.1
          · exact ih.done j hj
        rw [(hold j h0).1]
        exact h0
      · rcases hval j v hv with h1 | ⟨-, m, -, -, h1⟩
        · exact ih.cent j v h1
        · rw [h1]
          exact jump_cent i _ (head_cent ih.cent i) ζ m

lemma popped_mono (ζ : Source d) : Monotone (popped d k α c ζ) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

/-- A box which is never processed has the entrance `0`. -/
lemma entrance_never (ζ : Source d) (j : Site d) (h : ∀ n, j ∉ popped d k α c ζ n) :
    boxEntrance d k α c ζ j = 0 := by
  classical
  unfold boxEntrance
  rw [dite_eq_right]
  rintro ⟨n, hn⟩
  obtain ⟨m, hm⟩ := BoxLegal.entered_queued d k α c ζ n hn
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hm
  obtain ⟨t, ht⟩ := BoxLegal.queued_head d k α c ζ p m hp
  exact h (t + 1) (by simp [popped, ht])

/-- A step of the search reads only the trial of the head. -/
lemma queueStep_trial (ζ ζ' : Source d) (ent : Site d → Option (Site d)) (i : Site d)
    (q : List (Site d))
    (h : trial d k α c i ((ent i).getD 0) ζ = trial d k α c i ((ent i).getD 0) ζ') :
    queueStep d k α c ζ (ent, i :: q) = queueStep d k α c ζ' (ent, i :: q) := by
  have ho : trialOpen d k α c i ((ent i).getD 0) ζ = trialOpen d k α c i ((ent i).getD 0) ζ' := by
    unfold trialOpen
    rw [h]
  simp only [queueStep]
  rw [h, ho]

/-- The queue reads only the boxes processed. -/
lemma queue_same (ζ ζ' : Source d) (n : ℕ) (h : ∀ j ∈ popped d k α c ζ n, SameBox d k α j ζ ζ') :
    popped d k α c ζ' n = popped d k α c ζ n ∧ boxQueue d k α c ζ' n = boxQueue d k α c ζ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (popped_mono ζ (Nat.le_succ n) hj)
    refine ⟨by simp only [popped, h1, h2], ?_⟩
    rw [BoxLegal.boxQueue_succ, BoxLegal.boxQueue_succ, h2]
    have hg := (good (k := k) (α := α) (c := c) ζ n).cent
    have hp : ∀ i q, (boxQueue d k α c ζ n).2 = i :: q → SameBox d k α i ζ ζ' :=
      fun i q e => h i (by simp [popped, e])
    generalize boxQueue d k α c ζ n = s at hg hp ⊢
    obtain ⟨ent, q⟩ := s
    cases q with
    | nil => rfl
    | cons i q =>
      exact (queueStep_trial ζ ζ' ent i q (trial_same i _ (head_cent hg i) ζ ζ' (hp i q rfl))).symm

end ArwLongrange.StageB.BoxOrder
