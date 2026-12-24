/-
The process looks only at what it has read: stacks with the same pattern of jumps which agree on the
jumps read so far give the same state, and the same next reads.
-/
import LongRange.Forest.DomPosPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## One visit -/

section Pattern

variable {s s' : MStacks G} (hpat : ∀ y i, (s' y i).isSome = (s y i).isSome)
include hpat

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma nextJump_pattern (y : G) (i : ℕ) : nextJump s' y i = nextJump s y i := by
  classical
  have h : ∀ j, (s' y (i + j) ≠ none) ↔ (s y (i + j) ≠ none) := fun j => by
    simp only [← Option.isSome_iff_ne_none, hpat]
  unfold nextJump
  by_cases he : ∃ j, s y (i + j) ≠ none
  · rw [dite_eq_left ((exists_congr h).2 he), dite_eq_left he]
    exact Nat.find_congr' (h _)
  · rw [dite_eq_right (mt (exists_congr h).1 he), dite_eq_right he]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma oneLeft_pattern (y : G) (i : ℕ) :
    (oneLeft s' y i).1 = (oneLeft s y i).1 ∧ (oneLeft s' y i).2.1 = (oneLeft s y i).2.1 := by
  have := hpat y i
  unfold oneLeft
  cases h : s y i <;> cases h' : s' y i <;> simp [h, h'] at this ⊢

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- The number of instructions used and the bit left depend only on the pattern. -/
lemma visitAt_pattern (y : G) (i : ℕ) (b : Bool) :
    (visitAt s' y i b).1 = (visitAt s y i b).1 ∧
      (visitAt s' y i b).2.1 = (visitAt s y i b).2.1 := by
  cases b
  · exact oneLeft_pattern hpat y i
  have := hpat y (i + nextJump s y i)
  unfold visitAt
  simp only [ite_true, nextJump_pattern hpat]
  cases h : s y (i + nextJump s y i) <;> cases h' : s' y (i + nextJump s y i) <;>
    simp [h, h'] at this ⊢
  obtain ⟨h1, h2⟩ := oneLeft_pattern hpat y (i + nextJump s y i + 1)
  exact ⟨h1, h2⟩

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma readsOf_pattern (y : G) (i m : ℕ) (w : List (Fin 2)) :
    readsOf s' y i m w = readsOf s y i m w := by
  simp only [readsOf, hpat]

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
/-- A visit whose reads agree is the same visit. -/
lemma visitAt_congr (y : G) (i : ℕ) (b : Bool) (w : List (Fin 2))
    (h : ∀ q ∈ readsOf s y i (visitAt s y i b).1 w, s' q.2.1 q.2.2 = s q.2.1 q.2.2) :
    visitAt s' y i b = visitAt s y i b := by
  obtain ⟨h1, h2⟩ := visitAt_pattern hpat y i b
  have hk : ∀ k < (visitAt s y i b).1, s' y (i + k) = s y (i + k) := by
    intro k hk
    cases hs : s y (i + k) with
    | none =>
      have := hpat y (i + k)
      rw [hs] at this
      simpa using this
    | some t =>
      have hmem : k ∈ (List.range (visitAt s y i b).1).filter fun k => (s y (i + k)).isSome :=
        List.mem_filter.2 ⟨List.mem_range.2 hk, by simp [hs]⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      rw [← hs]
      exact h (w ++ [Fin.ofNat 2 j], y, i + k)
        (List.mem_map.2 ⟨(k, j), List.mem_zipIdx_iff_getElem?.2 hj, rfl⟩)
  refine Prod.ext h1 (Prod.ext h2 ?_)
  rw [← (visitAt_jumps s' y i b).1, ← (visitAt_jumps s y i b).1, h1]
  exact List.filterMap_congr fun k hk' => hk k (List.mem_range.1 hk')

/-- **One step**: the reads depend only on the pattern; if the stacks agree on them, the state and
the addresses are the same. -/
lemma step_congr (H : ℕ) (σ : PState G) (l : Lab G) :
    (labStep H s' σ l).reads = (labStep H s σ l).reads ∧
      ((∀ q ∈ (labStep H s σ l).reads, s' q.2.1 q.2.2 = s q.2.1 q.2.2) →
        step H s' σ = step H s σ ∧ labStep H s' σ l = labStep H s σ l) := by
  classical
  have hn := fun y i b => (visitAt_pattern hpat y i b).1
  have hr := readsOf_pattern hpat
  cases hc : σ.cur with
  | some e =>
    by_cases hb : numBound H (Fintype.card G) ≤ e.next
    · have hlab : ∀ t : MStacks G, labStep H t σ l = l := fun t => by
        simp only [labStep, hc, hb, true_or, ite_true]
      rw [hlab, hlab]
      exact ⟨rfl, fun _ => ⟨by simp only [step, hc, treeStep, hb, ite_true], rfl⟩⟩
    by_cases hp : Present e.tree e.next
    swap
    · have hlab : ∀ t : MStacks G, labStep H t σ l = l := fun t => by
        simp only [labStep, hc, hp, not_false_eq_true, or_true, ite_true]
      rw [hlab, hlab]
      exact ⟨rfl, fun _ => ⟨by
        simp only [step, hc, treeStep, hb, hp, not_false_eq_true, ite_true, ite_false], rfl⟩⟩
    cases hz : e.todo (e.next / 2) with
    | nil =>
      have hlab : ∀ t : MStacks G, labStep H t σ l = l := fun t => by
        simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false]
      rw [hlab, hlab]
      exact ⟨rfl, fun _ => ⟨by
        simp only [step, hc, treeStep, hb, hp, hz, not_true_eq_false, ite_false], rfl⟩⟩
    | cons z rest =>
      by_cases hbl : Blocked H e.seen e.tree e.next (z - e.root)
      · have hlab : ∀ t : MStacks G, labStep H t σ l = { l with
            todo := Function.update l.todo (e.next / 2) (l.todo (e.next / 2)).tail
            queue := l.queue ++ [(l.todo (e.next / 2)).headD []] } := fun t => by
          simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, ite_true]
        rw [hlab, hlab]
        exact ⟨rfl, fun _ => ⟨by
          simp only [step, hc, treeStep, hb, hp, hz, not_true_eq_false, ite_false, hbl,
            ite_true], rfl⟩⟩
      · set w := (l.todo (e.next / 2)).headD [] with hw
        have hlab : ∀ t : MStacks G, labStep H t σ l = { l with
            vert := Function.update l.vert e.next w
            todo := Function.update
              (Function.update l.todo (e.next / 2) (l.todo (e.next / 2)).tail) e.next
              (kidWords (visitAt t z (σ.log.count z) (σ.bit z)).2.2 w)
            arrivals := l.arrivals
              ∪ (kidWords (visitAt t z (σ.log.count z) (σ.bit z)).2.2 w).toFinset
            reads := l.reads ++ readsOf t z (σ.log.count z)
              (visitAt t z (σ.log.count z) (σ.bit z)).1 w } := fun t => by
          simp only [labStep, hc, hb, hp, hz, not_true_eq_false, or_self, ite_false, hbl, ← hw]
        refine ⟨by rw [hlab, hlab]; simp only [hn, hr], fun h => ?_⟩
        rw [hlab] at h
        have hv := visitAt_congr hpat z (σ.log.count z) (σ.bit z) w
          fun q hq => h q (List.mem_append_right _ hq)
        have hvs : visitSite s' σ z = visitSite s σ z := by unfold visitSite; rw [hv]
        refine ⟨by
          simp only [step, hc, treeStep, hb, hp, hz, not_true_eq_false, ite_false, hbl, hvs], ?_⟩
        rw [hlab, hlab, hv, hr]
  | none =>
    cases hq : σ.queue with
    | cons y q =>
      set w := l.queue.headD [] with hw
      have hlab : ∀ t : MStacks G,
          let v := visitAt t y (σ.log.count y) (σ.bit y)
          let T := v.2.2.filterMap id
          let K := kidWords v.2.2 w
          labStep H t σ l = { l with
            queue := l.queue.tail
              ++ ((T.zip K).filter fun p => decide (p.1 ∈ insert y σ.used)).map Prod.snd
            waiting := l.waiting
              ++ ((T.zip K).filter fun p => decide (p.1 ∉ insert y σ.used)).map Prod.snd
            arrivals := l.arrivals ∪ K.toFinset
            reads := l.reads ++ readsOf t y (σ.log.count y) v.1 w } := fun t => by
        simp only [labStep, hc, hq, ← hw, visitSite]
      refine ⟨by rw [hlab, hlab]; simp only [hn, hr], fun h => ?_⟩
      rw [hlab] at h
      have hv := visitAt_congr hpat y (σ.log.count y) (σ.bit y) w
        fun p hp => h p (List.mem_append_right _ hp)
      have hvs : visitSite s' σ y = visitSite s σ y := by unfold visitSite; rw [hv]
      refine ⟨by simp only [step, hc, hq, queueStep, hvs], ?_⟩
      rw [hlab, hlab, hv, hr]
    | nil =>
      cases hwt : σ.waiting with
      | nil =>
        have hlab : ∀ t : MStacks G, labStep H t σ l = l := fun t => by
          simp only [labStep, hc, hq, hwt]
        rw [hlab, hlab]
        exact ⟨rfl, fun _ => ⟨by simp only [step, hc, hq, hwt], rfl⟩⟩
      | cons x rest =>
        by_cases hx : x ∈ σ.used
        · have hlab : ∀ t : MStacks G, labStep H t σ l
              = { l with queue := [l.waiting.headD []], waiting := l.waiting.tail } := fun t => by
            simp only [labStep, hc, hq, hwt, hx, ite_true]
          rw [hlab, hlab]
          exact ⟨rfl, fun _ => ⟨by simp only [step, hc, hq, hwt, hx, ite_true], rfl⟩⟩
        · set w := l.waiting.headD [] with hw
          have hlab : ∀ t : MStacks G,
              let v := visitAt t x (σ.log.count x) (σ.bit x)
              let K := kidWords v.2.2 w
              labStep H t σ l = { l with
                waiting := l.waiting.tail
                vert := Function.update (fun _ => []) 1 w
                todo := Function.update (fun _ => []) 1 K
                arrivals := l.arrivals ∪ K.toFinset
                reads := l.reads ++ readsOf t x (σ.log.count x) v.1 w } := fun t => by
            simp only [labStep, hc, hq, hwt, hx, ite_false, ← hw]
          refine ⟨by rw [hlab, hlab]; simp only [hn, hr], fun h => ?_⟩
          rw [hlab] at h
          have hv := visitAt_congr hpat x (σ.log.count x) (σ.bit x) w
            fun p hp => h p (List.mem_append_right _ hp)
          have hvs : visitSite s' σ x = visitSite s σ x := by unfold visitSite; rw [hv]
          refine ⟨by simp only [step, hc, hq, hwt, hx, ite_false, rootStep, hvs], ?_⟩
          rw [hlab, hlab, hv, hr]

end Pattern

/-! ## All steps -/

theorem DomCausalPiece_holds : DomCausalPiece := by
  intro G _ _ _ H s s' a hpat
  have run : ∀ n, (∀ q ∈ readsAt H s a n, s' q.2.1 q.2.2 = s q.2.1 q.2.2) →
      labRun H s' a n = labRun H s a n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      unfold readsAt at h ih
      rw [labRun_succ] at h
      have e := ih fun q hq => h q (reads_prefix H s _ _ hq)
      obtain ⟨e1, e2⟩ := (step_congr hpat H _ _).2 h
      rw [labRun_succ, labRun_succ, e, e1, e2]
  intro n h
  refine ⟨run n h, ?_⟩
  unfold readsAt
  rw [labRun_succ, labRun_succ, run n h]
  exact (step_congr hpat H _ _).1

end Forest
end ArwLongrange
